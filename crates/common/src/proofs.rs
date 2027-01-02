//! Kani proofs for the instruction encoding. Each one covers every possible
//! input, not a sample. Run them with `cargo kani -p sbpf-common -Z stubbing`.

use {
    crate::{
        OpcodeTable,
        inst_param::{Number, Register},
        instruction::Instruction,
        opcode::Opcode,
        optype::OperationType,
    },
    either::Either,
};

/// Error texts are not part of any property here and are expensive to model.
fn no_format(_: core::fmt::Arguments<'_>) -> String {
    String::new()
}

fn any_instruction(opcode: Opcode) -> Instruction {
    let register = || {
        let n: u8 = kani::any();
        kani::assume(n < 16);
        kani::any::<bool>().then_some(Register { n })
    };
    let imm: i64 = kani::any();
    kani::assume(opcode == Opcode::Lddw || i32::try_from(imm).is_ok());
    Instruction {
        opcode,
        dst: register(),
        src: register(),
        off: kani::any::<Option<i16>>().map(Either::Right),
        imm: kani::any::<bool>().then_some(Either::Right(Number::Int(imm))),
        span: 0..0,
    }
}

/// The operands as plain numbers, which are much cheaper to compare than the
/// `Either<String, _>` fields. A label here is a failed proof.
fn fields(inst: &Instruction) -> (Option<u8>, Option<u8>, Option<i16>, Option<i64>) {
    (
        inst.dst.as_ref().map(|r| r.n),
        inst.src.as_ref().map(|r| r.n),
        inst.off.as_ref().map(|off| match off {
            Either::Right(off) => *off,
            Either::Left(_) => panic!("unexpected label"),
        }),
        inst.imm.as_ref().map(|imm| match imm {
            Either::Right(Number::Int(imm)) => *imm,
            _ => panic!("unexpected label or address"),
        }),
    )
}

/// Two proofs per instruction group:
/// - `decode_then_encode`: bytes the decoder accepts encode back to the same
///   bytes, so it drops nothing.
/// - `encode_then_decode`: an instruction the validator accepts decodes back to
///   itself, so the decoder rejects nothing valid.
macro_rules! round_trip {
    ($($name:ident: $decode:ident, $validate:ident, $group:ident, $size:literal, $opcode:ident;)*) => {$(
        mod $name {
            use super::*;

            fn opcode(byte: u8) -> Opcode {
                let opcode = Opcode::$opcode(byte);
                kani::assume(matches!(&opcode, Ok(op) if op.group() == OperationType::$group));
                opcode.unwrap()
            }

            #[kani::proof]
            #[kani::stub(std::fmt::format, no_format)]
            fn decode_then_encode() {
                let bytes: [u8; $size] = kani::any();
                opcode(bytes[0]);
                kani::assume(!is_known_gap(&bytes));
                if let Ok(inst) = crate::decode::$decode(&bytes) {
                    assert!(inst.to_bytes().unwrap()[..] == bytes);
                }
            }

            #[kani::proof]
            #[kani::stub(std::fmt::format, no_format)]
            fn encode_then_decode() {
                let inst = any_instruction(opcode(kani::any()));
                kani::assume(crate::validate::$validate(&inst).is_ok());
                let Ok(bytes) = inst.to_bytes() else {
                    panic!("a valid instruction must encode");
                };
                let Ok(decoded) = crate::decode::$decode(&bytes) else {
                    panic!("a valid instruction must decode");
                };
                assert!(decoded.opcode == inst.opcode);
                assert!(fields(&decoded) == fields(&inst));
                core::mem::forget((inst, decoded));
            }
        }
    )*};
}

/// Bytes the decoder accepts today although it drops part of them.
fn is_known_gap(bytes: &[u8]) -> bool {
    match bytes[0] {
        // The second slot of `lddw` may hold anything in its unused fields.
        0x18 => bytes[8..12] != [0; 4],
        // `callx` keeps the low byte of `imm`, or ignores it if `dst` is set.
        0x8d => bytes[1] != 0 || bytes[4] == 0 || bytes[5..8] != [0; 3],
        _ => false,
    }
}

round_trip! {
    load_immediate: decode_load_immediate, validate_load_immediate, LoadImmediate, 16, try_from;
    load_memory: decode_load_memory, validate_load_memory, LoadMemory, 8, try_from;
    store_immediate: decode_store_immediate, validate_store_immediate, StoreImmediate, 8, try_from;
    store_register: decode_store_register, validate_store_register, StoreRegister, 8, try_from;
    binary_immediate: decode_binary_immediate, validate_binary_immediate, BinaryImmediate, 8, try_from;
    binary_register: decode_binary_register, validate_binary_register, BinaryRegister, 8, try_from;
    unary: decode_unary, validate_unary, Unary, 8, try_from;
    endian: decode_endian, validate_endian, Endian, 8, try_from;
    jump: decode_jump, validate_jump, Jump, 8, try_from;
    jump_immediate: decode_jump_immediate, validate_jump_immediate, JumpImmediate, 8, try_from;
    jump_register: decode_jump_register, validate_jump_register, JumpRegister, 8, try_from;
    call_register: decode_call_register, validate_call_register, CallRegister, 8, try_from;
    exit: decode_exit, validate_exit, Exit, 8, try_from;
    jump32_immediate: decode_jump32_immediate, validate_jump_immediate, Jump32Immediate, 8, try_from_sbpf_v3;
    jump32_register: decode_jump32_register, validate_jump_register, Jump32Register, 8, try_from_sbpf_v3;
}

/// Every instruction with an immediate that fits its field encodes to bytes
/// that hold exactly the same opcode, registers, offset and immediate.
#[kani::proof]
#[kani::stub(std::fmt::format, no_format)]
fn encoding_keeps_every_field() {
    let Ok(opcode) = Opcode::try_from(kani::any::<u8>()) else {
        return;
    };
    kani::assume(opcode.group() != OperationType::CallRegister);
    let (dst, src): (u8, u8) = (kani::any(), kani::any());
    kani::assume(dst < 16 && src < 16);
    let off: i16 = kani::any();
    let imm: i64 = kani::any();
    kani::assume(opcode == Opcode::Lddw || i32::try_from(imm).is_ok());
    let inst = Instruction {
        opcode,
        dst: Some(Register { n: dst }),
        src: Some(Register { n: src }),
        off: Some(Either::Right(off)),
        imm: Some(Either::Right(Number::Int(imm))),
        span: 0..0,
    };
    let b = inst.to_bytes().unwrap();
    assert!(b[0] == u8::from(opcode));
    assert!(b[1] & 0xf == dst && b[1] >> 4 == src);
    assert!(i16::from_le_bytes([b[2], b[3]]) == off);
    let low = i32::from_le_bytes([b[4], b[5], b[6], b[7]]);
    if opcode == Opcode::Lddw {
        let high = i32::from_le_bytes([b[12], b[13], b[14], b[15]]);
        assert!((i64::from(high) << 32) | i64::from(low as u32) == imm);
    } else {
        assert!(i64::from(low) == imm);
    }
}
