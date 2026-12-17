import NistQuantum.Linear64

/-!
# Verified 320-Qubit NIST SP 800-232 ASCON Linear Layer: `ascon_linear_320_min_cnot`

- Total CNOTs: `1065`, Max Depth: `66`, Strict $P = I$: `False`
- Synchronized bit-for-bit with `data/ascon_linear_320_min_cnot.json` and `qasm/ascon_linear_320_min_cnot.qasm`.
-/

namespace NistQuantum

private def asconLinear320MinCnot_s0_b0 : LProg := (.seq (.seq (.seq (.cnot 19 0) (.cnot 10 55)) (.seq (.cnot 1 37) (.cnot 19 55))) (.seq (.seq (.cnot 28 0) (.cnot 10 46)) (.seq (.cnot 56 37) (.cnot 47 19))))
private def asconLinear320MinCnot_s0_b1 : LProg := (.seq (.seq (.seq (.cnot 38 10) (.cnot 56 28)) (.seq (.cnot 1 46) (.cnot 47 28))) (.seq (.seq (.cnot 38 19) (.cnot 20 1)) (.seq (.cnot 11 56) (.cnot 29 10))))
private def asconLinear320MinCnot_s0_b2 : LProg := (.seq (.seq (.seq (.cnot 2 38) (.cnot 29 1)) (.seq (.cnot 20 56) (.cnot 11 47))) (.seq (.seq (.cnot 2 47) (.cnot 57 29)) (.seq (.cnot 48 20) (.cnot 30 11))))
private def asconLinear320MinCnot_s0_b3 : LProg := (.seq (.seq (.seq (.cnot 30 2) (.cnot 39 20)) (.seq (.cnot 57 38) (.cnot 48 29))) (.seq (.seq (.cnot 39 11) (.cnot 21 2)) (.seq (.cnot 58 30) (.cnot 3 48))))
private def asconLinear320MinCnot_s0_b4 : LProg := (.seq (.seq (.seq (.cnot 12 57) (.cnot 3 39)) (.seq (.cnot 21 57) (.cnot 12 48))) (.seq (.seq (.cnot 49 30) (.cnot 58 39)) (.seq (.cnot 31 3) (.cnot 40 12))))
private def asconLinear320MinCnot_s0_b5 : LProg := (.seq (.seq (.seq (.cnot 49 21) (.cnot 22 58)) (.seq (.cnot 31 12) (.cnot 40 21))) (.seq (.seq (.cnot 13 49) (.cnot 22 3)) (.seq (.cnot 4 40) (.cnot 13 58))))
private def asconLinear320MinCnot_s0_b6 : LProg := (.seq (.seq (.seq (.cnot 59 31) (.cnot 50 22)) (.seq (.cnot 4 49) (.cnot 59 40))) (.seq (.seq (.cnot 41 13) (.cnot 50 31)) (.seq (.cnot 14 59) (.cnot 41 22))))
private def asconLinear320MinCnot_s0_b7 : LProg := (.seq (.seq (.seq (.cnot 32 13) (.cnot 23 4)) (.seq (.cnot 14 50) (.cnot 32 4))) (.seq (.seq (.cnot 23 59) (.cnot 5 41)) (.seq (.cnot 5 50) (.cnot 42 23))))
private def asconLinear320MinCnot_s0_b8 : LProg := (.seq (.seq (.seq (.cnot 60 41) (.cnot 51 32)) (.seq (.cnot 33 14) (.cnot 51 23))) (.seq (.seq (.cnot 60 32) (.cnot 42 14)) (.seq (.cnot 24 5) (.cnot 24 60))))
private def asconLinear320MinCnot_s0_b9 : LProg := (.seq (.seq (.seq (.cnot 6 42) (.cnot 33 5)) (.seq (.cnot 15 51) (.cnot 29 32))) (.seq (.seq (.cnot 23 20) (.cnot 11 14)) (.seq (.cnot 6 51) (.cnot 15 60))))
private def asconLinear320MinCnot_s0_b10 : LProg := (.seq (.seq (.seq (.cnot 61 33) (.cnot 52 24)) (.seq (.cnot 2 5) (.cnot 34 15))) (.seq (.seq (.cnot 43 24) (.cnot 52 33)) (.seq (.cnot 61 42) (.cnot 25 6))))
private def asconLinear320MinCnot_s0_b11 : LProg := (.seq (.seq (.seq (.cnot 43 15) (.cnot 34 6)) (.seq (.cnot 25 61) (.cnot 7 52))) (.seq (.seq (.cnot 7 43) (.cnot 62 34)) (.seq (.cnot 16 61) (.cnot 53 25))))
private def asconLinear320MinCnot_s0_b12 : LProg := (.seq (.seq (.seq (.cnot 62 43) (.cnot 53 34)) (.seq (.cnot 16 52) (.cnot 26 7))) (.seq (.seq (.cnot 44 25) (.cnot 26 62)) (.seq (.cnot 35 7) (.cnot 44 16))))
private def asconLinear320MinCnot_s0_b13 : LProg := (.seq (.seq (.seq (.cnot 17 53) (.cnot 31 34)) (.seq (.cnot 45 26) (.cnot 35 16))) (.seq (.seq (.cnot 17 62) (.cnot 63 44)) (.seq (.cnot 8 53) (.cnot 54 26))))
private def asconLinear320MinCnot_s0_b14 : LProg := (.seq (.seq (.seq (.cnot 45 17) (.cnot 8 44)) (.seq (.cnot 63 35) (.cnot 59 62))) (.seq (.seq (.cnot 26 20) (.cnot 36 17)) (.seq (.cnot 54 35) (.cnot 27 8))))
private def asconLinear320MinCnot_s0_b15 : LProg := (.seq (.seq (.seq (.cnot 18 63) (.cnot 38 44)) (.seq (.cnot 62 56) (.cnot 34 45))) (.seq (.seq (.cnot 36 8) (.cnot 20 14)) (.seq (.cnot 18 54) (.cnot 32 35))))
private def asconLinear320MinCnot_s0_b16 : LProg := (.seq (.seq (.seq (.cnot 27 63) (.cnot 41 44)) (.seq (.cnot 28 45) (.cnot 17 14))) (.seq (.seq (.cnot 35 18) (.cnot 9 54)) (.seq (.cnot 44 27) (.cnot 53 36))))
private def asconLinear320MinCnot_s0_b17 : LProg := (.seq (.seq (.seq (.cnot 56 45) (.cnot 14 18)) (.seq (.cnot 46 27) (.cnot 55 36))) (.seq (.seq (.cnot 44 45) (.cnot 53 9)) (.seq (.cnot 8 18) (.cnot 52 27))))
private def asconLinear320MinCnot_s0_b18 : LProg := (.seq (.seq (.seq (.cnot 50 36) (.cnot 6 45)) (.seq (.cnot 60 9) (.cnot 38 44))) (.seq (.seq (.cnot 37 18) (.cnot 49 27)) (.seq (.cnot 35 36) (.cnot 0 45))))
private def asconLinear320MinCnot_s0_b19 : LProg := (.seq (.seq (.seq (.cnot 34 9) (.cnot 41 44)) (.seq (.cnot 40 18) (.cnot 47 36))) (.seq (.seq (.cnot 3 45) (.cnot 12 9)) (.seq (.cnot 32 35) (.cnot 31 34))))
private def asconLinear320MinCnot_s0_b20 : LProg := (.seq (.seq (.seq (.cnot 43 18) (.cnot 61 36)) (.seq (.cnot 57 9) (.cnot 29 32))) (.seq (.seq (.cnot 5 18) (.cnot 58 36)) (.seq (.cnot 50 9) (.cnot 18 9))))
private def asconLinear320MinCnot_s0_b21 : LProg := (.seq (.seq (.seq (.cnot 27 18) (.cnot 28 9)) (.seq (.cnot 36 27) (.cnot 47 9))) (.seq (.seq (.cnot 21 18) (.cnot 63 9)) (.seq (.cnot 56 18) (.cnot 45 36))))
private def asconLinear320MinCnot_s0_b22 : LProg := (.seq (.seq (.seq (.cnot 14 27) (.cnot 15 9)) (.seq (.cnot 24 18) (.cnot 14 45))) (.seq (.seq (.cnot 20 36) (.cnot 62 56)) (.seq (.cnot 19 27) (.cnot 9 27))))
private def asconLinear320MinCnot_s0_b23 : LProg := (.seq (.seq (.seq (.cnot 18 36) (.cnot 20 14)) (.seq (.cnot 5 45) (.cnot 59 62))) (.seq (.seq (.cnot 16 18) (.cnot 1 9)) (.seq (.cnot 2 5) (.cnot 42 36))))
private def asconLinear320MinCnot_s0_b24 : LProg := (.seq (.seq (.seq (.cnot 11 14) (.cnot 19 45)) (.seq (.cnot 26 20) (.cnot 33 27))) (.seq (.seq (.cnot 10 18) (.cnot 7 9)) (.seq (.cnot 51 45) (.cnot 39 36))))
private def asconLinear320MinCnot_s0_b25 : LProg := (.seq (.seq (.seq (.cnot 17 14) (.cnot 22 27)) (.seq (.cnot 23 20) (.cnot 4 9))) (.seq (.seq (.cnot 13 18) (.cnot 60 45)) (.seq (.cnot 25 27) (.cnot 18 36))))
private def asconLinear320MinCnot_s0_b26 : LProg := (.seq (.seq (.seq (.cnot 9 27) (.cnot 8 45)) (.seq (.cnot 54 45) (.cnot 30 27))) (.seq (.seq (.cnot 22 45) (.cnot 57 45)) (.seq (.cnot 63 45) (.cnot 25 45))))
private def asconLinear320MinCnot_s0_b27 : LProg := (.cnot 48 45)
def asconLinear320MinCnot_s0 : LinearCirc64 :=
  { prog := (.seq (.seq (.seq (.seq asconLinear320MinCnot_s0_b0 (.seq asconLinear320MinCnot_s0_b1 asconLinear320MinCnot_s0_b2)) (.seq (.seq asconLinear320MinCnot_s0_b3 asconLinear320MinCnot_s0_b4) (.seq asconLinear320MinCnot_s0_b5 asconLinear320MinCnot_s0_b6))) (.seq (.seq asconLinear320MinCnot_s0_b7 (.seq asconLinear320MinCnot_s0_b8 asconLinear320MinCnot_s0_b9)) (.seq (.seq asconLinear320MinCnot_s0_b10 asconLinear320MinCnot_s0_b11) (.seq asconLinear320MinCnot_s0_b12 asconLinear320MinCnot_s0_b13)))) (.seq (.seq (.seq asconLinear320MinCnot_s0_b14 (.seq asconLinear320MinCnot_s0_b15 asconLinear320MinCnot_s0_b16)) (.seq (.seq asconLinear320MinCnot_s0_b17 asconLinear320MinCnot_s0_b18) (.seq asconLinear320MinCnot_s0_b19 asconLinear320MinCnot_s0_b20))) (.seq (.seq asconLinear320MinCnot_s0_b21 (.seq asconLinear320MinCnot_s0_b22 asconLinear320MinCnot_s0_b23)) (.seq (.seq asconLinear320MinCnot_s0_b24 asconLinear320MinCnot_s0_b25) (.seq asconLinear320MinCnot_s0_b26 asconLinear320MinCnot_s0_b27)))))
    perm := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] }

private def asconLinear320MinCnot_s1_b0 : LProg := (.seq (.seq (.seq (.cnot 34 12) (.cnot 19 44)) (.seq (.cnot 31 56) (.cnot 8 50))) (.seq (.seq (.cnot 25 28) (.cnot 40 62)) (.seq (.cnot 5 30) (.cnot 4 46))))
private def asconLinear320MinCnot_s1_b1 : LProg := (.seq (.seq (.seq (.cnot 20 42) (.cnot 10 52)) (.seq (.cnot 7 32) (.cnot 3 6))) (.seq (.seq (.cnot 53 54) (.cnot 33 36)) (.seq (.cnot 48 26) (.cnot 61 22))))
private def asconLinear320MinCnot_s1_b2 : LProg := (.seq (.seq (.seq (.cnot 11 14) (.cnot 63 2)) (.seq (.cnot 16 38) (.cnot 55 58))) (.seq (.seq (.cnot 60 18) (.cnot 39 0)) (.seq (.cnot 31 34) (.cnot 19 22))))
private def asconLinear320MinCnot_s1_b3 : LProg := (.seq (.seq (.seq (.cnot 5 8) (.cnot 37 40)) (.seq (.cnot 43 4) (.cnot 49 10))) (.seq (.seq (.cnot 17 20) (.cnot 32 29)) (.seq (.cnot 3 28) (.cnot 53 14))))
private def asconLinear320MinCnot_s1_b4 : LProg := (.seq (.seq (.seq (.cnot 33 58) (.cnot 61 0)) (.seq (.cnot 11 50) (.cnot 23 48))) (.seq (.seq (.cnot 63 24) (.cnot 13 16)) (.seq (.cnot 44 38) (.cnot 57 60))))
private def asconLinear320MinCnot_s1_b5 : LProg := (.seq (.seq (.seq (.cnot 51 54) (.cnot 1 62)) (.seq (.cnot 45 42) (.cnot 25 19))) (.seq (.seq (.cnot 37 12) (.cnot 9 34)) (.seq (.cnot 32 43) (.cnot 53 3))))
private def asconLinear320MinCnot_s1_b6 : LProg := (.seq (.seq (.seq (.cnot 11 36) (.cnot 47 61)) (.seq (.cnot 55 16) (.cnot 44 41))) (.seq (.seq (.cnot 35 49) (.cnot 51 26)) (.seq (.cnot 40 15) (.cnot 45 6))))
private def asconLinear320MinCnot_s1_b7 : LProg := (.seq (.seq (.seq (.cnot 59 20) (.cnot 25 31)) (.seq (.cnot 17 37) (.cnot 32 49))) (.seq (.seq (.cnot 53 9) (.cnot 47 3)) (.seq (.cnot 23 43) (.cnot 44 55))))
private def asconLinear320MinCnot_s1_b8 : LProg := (.seq (.seq (.seq (.cnot 11 25) (.cnot 53 56)) (.seq (.cnot 23 37) (.cnot 44 61))) (.seq (.seq (.cnot 35 55) (.cnot 45 31)) (.seq (.cnot 25 5) (.cnot 63 11))))
private def asconLinear320MinCnot_s1_b9 : LProg := (.seq (.seq (.seq (.cnot 17 25) (.cnot 63 23)) (.seq (.cnot 11 19) (.cnot 32 17))) (.seq (.seq (.cnot 53 32) (.cnot 33 53)) (.seq (.cnot 8 33) (.cnot 47 8))))
private def asconLinear320MinCnot_s1_b10 : LProg := (.seq (.seq (.seq (.cnot 30 33) (.cnot 63 47)) (.seq (.cnot 27 30) (.cnot 13 63))) (.seq (.seq (.cnot 35 47) (.cnot 52 13)) (.seq (.cnot 57 63) (.cnot 27 52))))
private def asconLinear320MinCnot_s1_b11 : LProg := (.seq (.seq (.seq (.cnot 2 27) (.cnot 10 52)) (.seq (.cnot 44 2) (.cnot 7 10))) (.seq (.seq (.cnot 24 27) (.cnot 17 44)) (.seq (.cnot 21 24) (.cnot 57 17))))
private def asconLinear320MinCnot_s1_b12 : LProg := (.seq (.seq (.seq (.cnot 7 57) (.cnot 46 7)) (.seq (.cnot 51 57) (.cnot 21 46))) (.seq (.seq (.cnot 18 21) (.cnot 4 46)) (.seq (.cnot 60 18) (.cnot 1 4))))
private def asconLinear320MinCnot_s1_b13 : LProg := (.seq (.seq (.seq (.cnot 35 60) (.cnot 40 18)) (.seq (.cnot 23 35) (.cnot 51 23))) (.seq (.seq (.cnot 1 51) (.cnot 11 23)) (.seq (.cnot 40 1) (.cnot 48 51))))
private def asconLinear320MinCnot_s1_b14 : LProg := (.seq (.seq (.seq (.cnot 12 23) (.cnot 54 40)) (.seq (.cnot 45 48) (.cnot 59 1))) (.seq (.seq (.cnot 34 23) (.cnot 26 51)) (.seq (.cnot 32 54) (.cnot 9 40))))
private def asconLinear320MinCnot_s1_b15 : LProg := (.seq (.seq (.seq (.cnot 62 1) (.cnot 37 23)) (.seq (.cnot 44 32) (.cnot 54 57))) (.seq (.seq (.cnot 15 40) (.cnot 25 44)) (.seq (.cnot 29 54) (.cnot 45 25))))
private def asconLinear320MinCnot_s1_b16 : LProg := (.seq (.seq (.seq (.cnot 59 45) (.cnot 31 25)) (.seq (.cnot 9 59) (.cnot 39 45))) (.seq (.seq (.cnot 25 23) (.cnot 6 31)) (.seq (.cnot 47 9) (.cnot 42 45))))
private def asconLinear320MinCnot_s1_b17 : LProg := (.seq (.seq (.seq (.cnot 34 59) (.cnot 56 25)) (.seq (.cnot 28 31) (.cnot 23 40))) (.seq (.seq (.cnot 11 47) (.cnot 35 9)) (.seq (.cnot 20 45) (.cnot 56 59))))
private def asconLinear320MinCnot_s1_b18 : LProg := (.seq (.seq (.seq (.cnot 14 25) (.cnot 39 11)) (.seq (.cnot 55 47) (.cnot 49 35))) (.seq (.seq (.cnot 3 9) (.cnot 53 39)) (.seq (.cnot 19 11) (.cnot 61 47))))
private def asconLinear320MinCnot_s1_b19 : LProg := (.seq (.seq (.seq (.cnot 43 35) (.cnot 48 9)) (.seq (.cnot 19 53) (.cnot 36 47))) (.seq (.seq (.cnot 46 35) (.cnot 6 9)) (.seq (.cnot 14 39) (.cnot 0 11))))
private def asconLinear320MinCnot_s1_b20 : LProg := (.seq (.seq (.seq (.cnot 44 53) (.cnot 5 19)) (.seq (.cnot 58 47) (.cnot 24 35))) (.seq (.seq (.cnot 36 39) (.cnot 22 11)) (.seq (.cnot 17 53) (.cnot 55 44))))
private def asconLinear320MinCnot_s1_b21 : LProg := (.seq (.seq (.seq (.cnot 2 19) (.cnot 5 44)) (.seq (.cnot 32 53) (.cnot 16 55))) (.seq (.seq (.cnot 43 17) (.cnot 41 2)) (.seq (.cnot 49 44) (.cnot 63 53))))
private def asconLinear320MinCnot_s1_b22 : LProg := (.seq (.seq (.seq (.cnot 50 5) (.cnot 18 17)) (.seq (.cnot 38 55) (.cnot 61 32))) (.seq (.seq (.cnot 29 43) (.cnot 37 17)) (.seq (.cnot 8 5) (.cnot 3 32))))
private def asconLinear320MinCnot_s1_b23 : LProg := (.seq (.seq (.seq (.cnot 30 44) (.cnot 58 53)) (.seq (.cnot 22 61) (.cnot 10 49))) (.seq (.seq (.cnot 55 63) (.cnot 4 43)) (.seq (.cnot 15 18) (.cnot 41 38))))
private def asconLinear320MinCnot_s1_b24 : LProg := (.seq (.seq (.seq (.cnot 0 32) (.cnot 16 53)) (.seq (.cnot 60 63) (.cnot 51 43))) (.seq (.seq (.cnot 1 37) (.cnot 5 3)) (.seq (.cnot 52 44) (.cnot 20 37))))
private def asconLinear320MinCnot_s1_b25 : LProg := (.seq (.cnot 45 32) (.cnot 28 3))
def asconLinear320MinCnot_s1 : LinearCirc64 :=
  { prog := (.seq (.seq (.seq (.seq asconLinear320MinCnot_s1_b0 (.seq asconLinear320MinCnot_s1_b1 asconLinear320MinCnot_s1_b2)) (.seq asconLinear320MinCnot_s1_b3 (.seq asconLinear320MinCnot_s1_b4 asconLinear320MinCnot_s1_b5))) (.seq (.seq asconLinear320MinCnot_s1_b6 (.seq asconLinear320MinCnot_s1_b7 asconLinear320MinCnot_s1_b8)) (.seq (.seq asconLinear320MinCnot_s1_b9 asconLinear320MinCnot_s1_b10) (.seq asconLinear320MinCnot_s1_b11 asconLinear320MinCnot_s1_b12)))) (.seq (.seq (.seq asconLinear320MinCnot_s1_b13 (.seq asconLinear320MinCnot_s1_b14 asconLinear320MinCnot_s1_b15)) (.seq asconLinear320MinCnot_s1_b16 (.seq asconLinear320MinCnot_s1_b17 asconLinear320MinCnot_s1_b18))) (.seq (.seq asconLinear320MinCnot_s1_b19 (.seq asconLinear320MinCnot_s1_b20 asconLinear320MinCnot_s1_b21)) (.seq (.seq asconLinear320MinCnot_s1_b22 asconLinear320MinCnot_s1_b23) (.seq asconLinear320MinCnot_s1_b24 asconLinear320MinCnot_s1_b25)))))
    perm := [0, 62, 2, 32, 4, 19, 6, 7, 8, 9, 10, 50, 23, 13, 14, 40, 16, 25, 18, 53, 20, 21, 22, 37, 24, 11, 51, 27, 28, 43, 30, 31, 29, 33, 34, 49, 36, 12, 55, 39, 15, 38, 45, 17, 41, 42, 46, 61, 48, 35, 5, 26, 52, 3, 54, 44, 56, 57, 58, 59, 60, 47, 1, 63] }

private def asconLinear320MinCnot_s2_b0 : LProg := (.seq (.seq (.seq (.cnot 40 46) (.cnot 44 50)) (.seq (.cnot 24 18) (.cnot 20 14))) (.seq (.seq (.cnot 4 10) (.cnot 52 58)) (.seq (.cnot 12 6) (.cnot 33 34))))
private def asconLinear320MinCnot_s2_b1 : LProg := (.seq (.seq (.seq (.cnot 32 26) (.cnot 63 0)) (.seq (.cnot 48 42) (.cnot 35 36))) (.seq (.seq (.cnot 43 38) (.cnot 21 22)) (.seq (.cnot 60 54) (.cnot 61 56))))
private def asconLinear320MinCnot_s2_b2 : LProg := (.seq (.seq (.seq (.cnot 8 2) (.cnot 45 40)) (.seq (.cnot 49 44) (.cnot 23 24))) (.seq (.seq (.cnot 19 20) (.cnot 9 4)) (.seq (.cnot 33 28) (.cnot 57 52))))
private def asconLinear320MinCnot_s2_b3 : LProg := (.seq (.seq (.seq (.cnot 11 12) (.cnot 31 32)) (.seq (.cnot 47 48) (.cnot 43 42))) (.seq (.seq (.cnot 41 46) (.cnot 36 30)) (.seq (.cnot 21 16) (.cnot 61 62))))
private def asconLinear320MinCnot_s2_b4 : LProg := (.seq (.seq (.seq (.cnot 53 58) (.cnot 59 60)) (.seq (.cnot 55 54) (.cnot 7 8))) (.seq (.seq (.cnot 15 14) (.cnot 40 49)) (.seq (.cnot 24 29) (.cnot 19 18))))
private def asconLinear320MinCnot_s2_b5 : LProg := (.seq (.seq (.seq (.cnot 23 33) (.cnot 52 51)) (.seq (.cnot 35 11) (.cnot 45 50))) (.seq (.seq (.cnot 43 44) (.cnot 36 41)) (.seq (.cnot 48 53) (.cnot 56 55))))
private def asconLinear320MinCnot_s2_b6 : LProg := (.seq (.seq (.seq (.cnot 60 1) (.cnot 28 27)) (.seq (.cnot 20 25) (.cnot 32 38))) (.seq (.seq (.cnot 40 34) (.cnot 35 31)) (.seq (.cnot 36 43) (.cnot 21 33))))
private def asconLinear320MinCnot_s2_b7 : LProg := (.seq (.seq (.seq (.cnot 28 26) (.cnot 32 49)) (.seq (.cnot 40 39) (.cnot 35 23))) (.seq (.seq (.cnot 31 30) (.cnot 32 37)) (.seq (.cnot 24 40) (.cnot 47 35))))
private def asconLinear320MinCnot_s2_b8 : LProg := (.seq (.seq (.seq (.cnot 56 31) (.cnot 19 24)) (.seq (.cnot 9 19) (.cnot 63 9))) (.seq (.seq (.cnot 7 19) (.cnot 52 63)) (.seq (.cnot 61 9) (.cnot 47 52))))
private def asconLinear320MinCnot_s2_b9 : LProg := (.seq (.seq (.seq (.cnot 48 63) (.cnot 45 47)) (.seq (.cnot 43 48) (.cnot 7 52))) (.seq (.seq (.cnot 36 45) (.cnot 57 47)) (.seq (.cnot 56 43) (.cnot 21 36))))
private def asconLinear320MinCnot_s2_b10 : LProg := (.seq (.seq (.seq (.cnot 43 45) (.cnot 61 21)) (.seq (.cnot 60 43) (.cnot 59 61))) (.seq (.seq (.cnot 60 21) (.cnot 57 59)) (.seq (.cnot 7 61) (.cnot 56 57))))
private def asconLinear320MinCnot_s2_b11 : LProg := (.seq (.seq (.seq (.cnot 0 59) (.cnot 7 56)) (.seq (.cnot 5 0) (.cnot 62 57))) (.seq (.seq (.cnot 6 7) (.cnot 4 62)) (.seq (.cnot 11 56) (.cnot 5 6))))
private def asconLinear320MinCnot_s2_b12 : LProg := (.seq (.seq (.seq (.cnot 10 5) (.cnot 12 6)) (.seq (.cnot 4 10) (.cnot 3 4))) (.seq (.seq (.cnot 16 10) (.cnot 2 3)) (.seq (.cnot 60 2) (.cnot 36 60))))
private def asconLinear320MinCnot_s2_b13 : LProg := (.seq (.seq (.seq (.cnot 8 2) (.cnot 24 36)) (.seq (.cnot 12 24) (.cnot 17 12))) (.seq (.seq (.cnot 18 24) (.cnot 16 17)) (.seq (.cnot 15 16) (.cnot 22 17))))
private def asconLinear320MinCnot_s2_b14 : LProg := (.seq (.seq (.seq (.cnot 8 15) (.cnot 28 22)) (.seq (.cnot 13 8) (.cnot 20 15))) (.seq (.seq (.cnot 11 13) (.cnot 14 15)) (.seq (.cnot 40 11) (.cnot 23 13))))
private def asconLinear320MinCnot_s2_b15 : LProg := (.seq (.seq (.seq (.cnot 28 40) (.cnot 31 11)) (.seq (.cnot 24 13) (.cnot 20 28))) (.seq (.seq (.cnot 34 40) (.cnot 12 24)) (.seq (.cnot 23 20) (.cnot 32 28))))
private def asconLinear320MinCnot_s2_b16 : LProg := (.seq (.seq (.seq (.cnot 29 40) (.cnot 60 23)) (.seq (.cnot 26 28) (.cnot 25 20))) (.seq (.seq (.cnot 32 60) (.cnot 43 23)) (.seq (.cnot 27 26) (.cnot 35 32))))
private def asconLinear320MinCnot_s2_b17 : LProg := (.seq (.seq (.seq (.cnot 48 43) (.cnot 21 60)) (.seq (.cnot 33 23) (.cnot 56 35))) (.seq (.seq (.cnot 9 21) (.cnot 49 60)) (.seq (.cnot 42 48) (.cnot 22 33))))
private def asconLinear320MinCnot_s2_b18 : LProg := (.seq (.seq (.seq (.cnot 37 32) (.cnot 52 35)) (.seq (.cnot 31 56) (.cnot 62 9))) (.seq (.seq (.cnot 48 32) (.cnot 38 49)) (.seq (.cnot 27 22) (.cnot 35 11))))
private def asconLinear320MinCnot_s2_b19 : LProg := (.seq (.seq (.seq (.cnot 19 56) (.cnot 23 31)) (.seq (.cnot 61 52) (.cnot 4 62))) (.seq (.seq (.cnot 44 49) (.cnot 41 48)) (.seq (.cnot 43 35) (.cnot 45 23))))
private def asconLinear320MinCnot_s2_b20 : LProg := (.seq (.seq (.seq (.cnot 38 31) (.cnot 15 19)) (.seq (.cnot 2 61) (.cnot 39 49))) (.seq (.seq (.cnot 63 35) (.cnot 44 45)) (.seq (.cnot 54 43) (.cnot 34 23))))
private def asconLinear320MinCnot_s2_b21 : LProg := (.seq (.seq (.seq (.cnot 37 38) (.cnot 8 15)) (.seq (.cnot 1 2) (.cnot 35 21))) (.seq (.seq (.cnot 55 43) (.cnot 50 45)) (.seq (.cnot 53 63) (.cnot 39 34))))
private def asconLinear320MinCnot_s2_b22 : LProg := (.seq (.seq (.seq (.cnot 21 56) (.cnot 58 63)) (.seq (.cnot 43 52) (.cnot 6 35))) (.seq (.seq (.cnot 56 36) (.cnot 10 21)) (.seq (.cnot 53 43) (.cnot 1 35))))
private def asconLinear320MinCnot_s2_b23 : LProg := (.seq (.seq (.seq (.cnot 63 59) (.cnot 36 11)) (.seq (.cnot 28 56) (.cnot 16 10))) (.seq (.seq (.cnot 0 35) (.cnot 11 60)) (.seq (.cnot 30 36) (.cnot 25 28))))
private def asconLinear320MinCnot_s2_b24 : LProg := (.seq (.seq (.seq (.cnot 41 11) (.cnot 60 52)) (.seq (.cnot 36 20) (.cnot 46 11))) (.seq (.seq (.cnot 45 60) (.cnot 29 36)) (.seq (.cnot 11 47) (.cnot 51 60))))
private def asconLinear320MinCnot_s2_b25 : LProg := (.seq (.cnot 55 45) (.cnot 51 11))
def asconLinear320MinCnot_s2 : LinearCirc64 :=
  { prog := (.seq (.seq (.seq (.seq asconLinear320MinCnot_s2_b0 (.seq asconLinear320MinCnot_s2_b1 asconLinear320MinCnot_s2_b2)) (.seq asconLinear320MinCnot_s2_b3 (.seq asconLinear320MinCnot_s2_b4 asconLinear320MinCnot_s2_b5))) (.seq (.seq asconLinear320MinCnot_s2_b6 (.seq asconLinear320MinCnot_s2_b7 asconLinear320MinCnot_s2_b8)) (.seq (.seq asconLinear320MinCnot_s2_b9 asconLinear320MinCnot_s2_b10) (.seq asconLinear320MinCnot_s2_b11 asconLinear320MinCnot_s2_b12)))) (.seq (.seq (.seq asconLinear320MinCnot_s2_b13 (.seq asconLinear320MinCnot_s2_b14 asconLinear320MinCnot_s2_b15)) (.seq asconLinear320MinCnot_s2_b16 (.seq asconLinear320MinCnot_s2_b17 asconLinear320MinCnot_s2_b18))) (.seq (.seq asconLinear320MinCnot_s2_b19 (.seq asconLinear320MinCnot_s2_b20 asconLinear320MinCnot_s2_b21)) (.seq (.seq asconLinear320MinCnot_s2_b22 asconLinear320MinCnot_s2_b23) (.seq asconLinear320MinCnot_s2_b24 asconLinear320MinCnot_s2_b25)))))
    perm := [35, 2, 3, 4, 5, 6, 7, 8, 19, 10, 21, 12, 13, 15, 14, 16, 17, 24, 18, 25, 56, 22, 33, 29, 20, 28, 26, 27, 40, 36, 30, 37, 31, 34, 23, 41, 32, 38, 49, 39, 46, 48, 42, 44, 50, 11, 47, 53, 52, 45, 60, 51, 58, 43, 54, 55, 57, 63, 59, 1, 61, 62, 9, 0] }

private def asconLinear320MinCnot_s3_b0 : LProg := (.seq (.seq (.seq (.cnot 0 10) (.cnot 44 37)) (.seq (.cnot 50 57) (.cnot 13 20))) (.seq (.seq (.cnot 54 0) (.cnot 27 37)) (.seq (.cnot 17 10) (.cnot 44 54))))
private def asconLinear320MinCnot_s3_b1 : LProg := (.seq (.seq (.seq (.cnot 34 27) (.cnot 7 0)) (.seq (.cnot 34 44) (.cnot 17 27))) (.seq (.seq (.cnot 61 54) (.cnot 7 17)) (.seq (.cnot 24 34) (.cnot 51 44))))
private def asconLinear320MinCnot_s3_b2 : LProg := (.seq (.seq (.seq (.cnot 24 17) (.cnot 61 7)) (.seq (.cnot 41 34) (.cnot 14 24))) (.seq (.seq (.cnot 4 61) (.cnot 14 7)) (.seq (.cnot 51 61) (.cnot 31 24))))
private def asconLinear320MinCnot_s3_b3 : LProg := (.seq (.seq (.seq (.cnot 4 14) (.cnot 58 51)) (.seq (.cnot 41 51) (.cnot 58 4))) (.seq (.seq (.cnot 21 14) (.cnot 48 58)) (.seq (.cnot 31 41) (.cnot 11 4))))
private def asconLinear320MinCnot_s3_b4 : LProg := (.seq (.seq (.seq (.cnot 48 41) (.cnot 38 31)) (.seq (.cnot 1 58) (.cnot 38 48))) (.seq (.seq (.cnot 21 31) (.cnot 28 38)) (.seq (.cnot 11 21) (.cnot 55 48))))
private def asconLinear320MinCnot_s3_b5 : LProg := (.seq (.seq (.seq (.cnot 28 21) (.cnot 18 11)) (.seq (.cnot 45 38) (.cnot 18 28))) (.seq (.seq (.cnot 1 11) (.cnot 8 18)) (.seq (.cnot 55 1) (.cnot 35 28))))
private def asconLinear320MinCnot_s3_b6 : LProg := (.seq (.seq (.seq (.cnot 8 1) (.cnot 62 55)) (.seq (.cnot 25 18) (.cnot 62 8))) (.seq (.seq (.cnot 45 55) (.cnot 52 62)) (.seq (.cnot 35 45) (.cnot 15 8))))
private def asconLinear320MinCnot_s3_b7 : LProg := (.seq (.seq (.seq (.cnot 52 45) (.cnot 25 35)) (.seq (.cnot 5 62) (.cnot 42 52))) (.seq (.seq (.cnot 32 25) (.cnot 42 35)) (.seq (.cnot 15 25) (.cnot 59 52))))
private def asconLinear320MinCnot_s3_b8 : LProg := (.seq (.seq (.seq (.cnot 32 42) (.cnot 22 15)) (.seq (.cnot 5 15) (.cnot 22 32))) (.seq (.seq (.cnot 49 42) (.cnot 12 22)) (.seq (.cnot 59 5) (.cnot 39 32))))
private def asconLinear320MinCnot_s3_b9 : LProg := (.seq (.seq (.seq (.cnot 12 5) (.cnot 2 59)) (.seq (.cnot 29 22) (.cnot 27 32))) (.seq (.seq (.cnot 2 12) (.cnot 49 59)) (.seq (.cnot 56 2) (.cnot 39 49))))
private def asconLinear320MinCnot_s3_b10 : LProg := (.seq (.seq (.seq (.cnot 19 12) (.cnot 54 59)) (.seq (.cnot 56 49) (.cnot 29 39))) (.seq (.seq (.cnot 9 2) (.cnot 46 39)) (.seq (.cnot 19 29) (.cnot 63 56))))
private def asconLinear320MinCnot_s3_b11 : LProg := (.seq (.seq (.seq (.cnot 49 44) (.cnot 46 56)) (.seq (.cnot 36 29) (.cnot 9 19))) (.seq (.seq (.cnot 59 39) (.cnot 36 46)) (.seq (.cnot 26 19) (.cnot 63 9))))
private def asconLinear320MinCnot_s3_b12 : LProg := (.seq (.seq (.seq (.cnot 26 36) (.cnot 16 9)) (.seq (.cnot 53 46) (.cnot 6 63))) (.seq (.seq (.cnot 16 26) (.cnot 53 63)) (.seq (.cnot 43 36) (.cnot 41 46))))
private def asconLinear320MinCnot_s3_b13 : LProg := (.seq (.seq (.seq (.cnot 6 16) (.cnot 60 53)) (.seq (.cnot 33 26) (.cnot 36 31))) (.seq (.seq (.cnot 60 6) (.cnot 43 53)) (.seq (.cnot 23 16) (.cnot 31 7))))
private def asconLinear320MinCnot_s3_b14 : LProg := (.seq (.seq (.seq (.cnot 26 21) (.cnot 33 43)) (.seq (.cnot 50 60) (.cnot 7 12))) (.seq (.seq (.cnot 11 16) (.cnot 43 50)) (.seq (.cnot 23 33) (.cnot 57 43))))
private def asconLinear320MinCnot_s3_b15 : LProg := (.seq (.seq (.seq (.cnot 40 33) (.cnot 13 23)) (.seq (.cnot 40 57) (.cnot 6 13))) (.seq (.seq (.cnot 46 43) (.cnot 30 40)) (.seq (.cnot 9 6) (.cnot 17 43))))
private def asconLinear320MinCnot_s3_b16 : LProg := (.seq (.seq (.seq (.cnot 23 30) (.cnot 20 6)) (.seq (.cnot 47 40) (.cnot 22 43))) (.seq (.seq (.cnot 4 6) (.cnot 3 20)) (.seq (.cnot 38 43) (.cnot 12 47))))
private def asconLinear320MinCnot_s3_b17 : LProg := (.seq (.seq (.seq (.cnot 32 23) (.cnot 1 6)) (.seq (.cnot 34 43) (.cnot 33 47))) (.seq (.seq (.cnot 60 3) (.cnot 53 23)) (.seq (.cnot 44 6) (.cnot 28 47))))
private def asconLinear320MinCnot_s3_b18 : LProg := (.seq (.seq (.seq (.cnot 5 60) (.cnot 48 23)) (.seq (.cnot 6 23) (.cnot 63 47))) (.seq (.seq (.cnot 21 60) (.cnot 58 47)) (.seq (.cnot 43 6) (.cnot 39 60))))
private def asconLinear320MinCnot_s3_b19 : LProg := (.seq (.seq (.seq (.cnot 18 23) (.cnot 0 60)) (.seq (.cnot 47 43) (.cnot 31 6))) (.seq (.seq (.cnot 55 60) (.cnot 24 47)) (.seq (.cnot 39 43) (.cnot 63 6))))
private def asconLinear320MinCnot_s3_b20 : LProg := (.seq (.seq (.seq (.cnot 60 6) (.cnot 29 47)) (.seq (.cnot 59 39) (.cnot 16 43))) (.seq (.seq (.cnot 47 60) (.cnot 32 43)) (.seq (.cnot 10 6) (.cnot 23 47))))
private def asconLinear320MinCnot_s3_b21 : LProg := (.seq (.seq (.seq (.cnot 44 60) (.cnot 52 43)) (.seq (.cnot 27 32) (.cnot 15 6))) (.seq (.seq (.cnot 12 23) (.cnot 16 60)) (.seq (.cnot 21 47) (.cnot 49 44))))
private def asconLinear320MinCnot_s3_b22 : LProg := (.seq (.seq (.seq (.cnot 45 43) (.cnot 61 6)) (.seq (.cnot 7 12) (.cnot 16 23))) (.seq (.seq (.cnot 48 60) (.cnot 26 21)) (.seq (.cnot 42 43) (.cnot 20 6))))
private def asconLinear320MinCnot_s3_b23 : LProg := (.seq (.seq (.seq (.cnot 22 47) (.cnot 59 23)) (.seq (.cnot 31 7) (.cnot 11 16))) (.seq (.seq (.cnot 4 43) (.cnot 40 47)) (.seq (.cnot 56 60) (.cnot 2 6))))
private def asconLinear320MinCnot_s3_b24 : LProg := (.seq (.seq (.seq (.cnot 46 23) (.cnot 36 31)) (.seq (.cnot 61 47) (.cnot 8 6))) (.seq (.seq (.cnot 9 43) (.cnot 54 59)) (.seq (.cnot 51 60) (.cnot 41 46))))
private def asconLinear320MinCnot_s3_b25 : LProg := (.seq (.seq (.seq (.cnot 34 60) (.cnot 15 23)) (.seq (.cnot 35 47) (.cnot 58 6))) (.seq (.seq (.cnot 37 43) (.cnot 57 60)) (.seq (.cnot 19 43) (.cnot 10 23))))
private def asconLinear320MinCnot_s3_b26 : LProg := (.seq (.seq (.seq (.cnot 42 47) (.cnot 14 43)) (.seq (.cnot 45 60) (.cnot 51 23))) (.seq (.seq (.cnot 2 47) (.cnot 57 43)) (.seq (.cnot 17 47) (.cnot 62 60))))
private def asconLinear320MinCnot_s3_b27 : LProg := (.seq (.seq (.seq (.cnot 25 23) (.cnot 37 47)) (.seq (.cnot 5 23) (.cnot 53 60))) (.seq (.seq (.cnot 0 23) (.cnot 56 23)) (.seq (.cnot 14 23) (.cnot 19 23))))
def asconLinear320MinCnot_s3 : LinearCirc64 :=
  { prog := (.seq (.seq (.seq (.seq asconLinear320MinCnot_s3_b0 (.seq asconLinear320MinCnot_s3_b1 asconLinear320MinCnot_s3_b2)) (.seq (.seq asconLinear320MinCnot_s3_b3 asconLinear320MinCnot_s3_b4) (.seq asconLinear320MinCnot_s3_b5 asconLinear320MinCnot_s3_b6))) (.seq (.seq asconLinear320MinCnot_s3_b7 (.seq asconLinear320MinCnot_s3_b8 asconLinear320MinCnot_s3_b9)) (.seq (.seq asconLinear320MinCnot_s3_b10 asconLinear320MinCnot_s3_b11) (.seq asconLinear320MinCnot_s3_b12 asconLinear320MinCnot_s3_b13)))) (.seq (.seq (.seq asconLinear320MinCnot_s3_b14 (.seq asconLinear320MinCnot_s3_b15 asconLinear320MinCnot_s3_b16)) (.seq (.seq asconLinear320MinCnot_s3_b17 asconLinear320MinCnot_s3_b18) (.seq asconLinear320MinCnot_s3_b19 asconLinear320MinCnot_s3_b20))) (.seq (.seq asconLinear320MinCnot_s3_b21 (.seq asconLinear320MinCnot_s3_b22 asconLinear320MinCnot_s3_b23)) (.seq (.seq asconLinear320MinCnot_s3_b24 asconLinear320MinCnot_s3_b25) (.seq asconLinear320MinCnot_s3_b26 asconLinear320MinCnot_s3_b27)))))
    perm := [10, 11, 12, 20, 14, 15, 16, 17, 18, 19, 23, 21, 22, 30, 24, 25, 26, 27, 28, 29, 47, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 50, 44, 45, 46, 43, 48, 49, 57, 51, 52, 53, 54, 55, 56, 60, 58, 59, 3, 61, 62, 63, 0, 1, 2, 6, 4, 5, 13, 7, 8, 9] }

private def asconLinear320MinCnot_s4_b0 : LProg := (.seq (.seq (.seq (.cnot 30 0) (.cnot 51 58)) (.seq (.cnot 17 10) (.cnot 46 12))) (.seq (.seq (.cnot 33 26) (.cnot 15 38)) (.seq (.cnot 20 50) (.cnot 1 24))))
private def asconLinear320MinCnot_s4_b1 : LProg := (.seq (.seq (.seq (.cnot 19 42) (.cnot 47 6)) (.seq (.cnot 3 60) (.cnot 57 16))) (.seq (.seq (.cnot 18 52) (.cnot 36 2)) (.seq (.cnot 55 14) (.cnot 11 4))))
private def asconLinear320MinCnot_s4_b2 : LProg := (.seq (.seq (.seq (.cnot 9 32) (.cnot 21 44)) (.seq (.cnot 29 22) (.cnot 49 8))) (.seq (.seq (.cnot 28 58) (.cnot 7 30)) (.seq (.cnot 10 44) (.cnot 33 56))))
private def asconLinear320MinCnot_s4_b3 : LProg := (.seq (.seq (.seq (.cnot 53 46) (.cnot 15 8)) (.seq (.cnot 5 12) (.cnot 38 4))) (.seq (.seq (.cnot 54 20) (.cnot 47 40)) (.seq (.cnot 3 26) (.cnot 43 50))))
private def asconLinear320MinCnot_s4_b4 : LProg := (.seq (.seq (.seq (.cnot 48 18) (.cnot 11 52)) (.seq (.cnot 41 57) (.cnot 21 14))) (.seq (.seq (.cnot 49 42) (.cnot 13 6)) (.seq (.cnot 59 2) (.cnot 10 51))))
private def asconLinear320MinCnot_s4_b5 : LProg := (.seq (.seq (.seq (.cnot 62 28) (.cnot 30 33)) (.seq (.cnot 19 15) (.cnot 46 0))) (.seq (.seq (.cnot 38 45) (.cnot 56 22)) (.seq (.cnot 61 54) (.cnot 17 40))))
private def asconLinear320MinCnot_s4_b6 : LProg := (.seq (.seq (.seq (.cnot 43 36) (.cnot 55 48)) (.seq (.cnot 41 18) (.cnot 13 20))) (.seq (.seq (.cnot 5 62) (.cnot 30 60)) (.seq (.cnot 1 15) (.cnot 46 23))))
private def asconLinear320MinCnot_s4_b7 : LProg := (.seq (.seq (.seq (.cnot 19 33) (.cnot 56 38)) (.seq (.cnot 54 24) (.cnot 43 57))) (.seq (.seq (.cnot 55 10) (.cnot 21 28)) (.seq (.cnot 25 48) (.cnot 13 36))))
private def asconLinear320MinCnot_s4_b8 : LProg := (.seq (.seq (.seq (.cnot 30 10) (.cnot 46 16)) (.seq (.cnot 19 5) (.cnot 56 63))) (.seq (.seq (.cnot 54 31) (.cnot 62 32)) (.seq (.cnot 59 38) (.cnot 30 37))))
private def asconLinear320MinCnot_s4_b9 : LProg := (.seq (.seq (.seq (.cnot 46 5) (.cnot 47 19)) (.seq (.cnot 49 56) (.cnot 62 39))) (.seq (.seq (.cnot 1 30) (.cnot 47 46)) (.seq (.cnot 56 3) (.cnot 55 19))))
private def asconLinear320MinCnot_s4_b10 : LProg := (.seq (.seq (.seq (.cnot 47 1) (.cnot 56 17)) (.seq (.cnot 11 55) (.cnot 30 9))) (.seq (.seq (.cnot 27 47) (.cnot 61 1)) (.seq (.cnot 41 11) (.cnot 30 46))))
private def asconLinear320MinCnot_s4_b11 : LProg := (.seq (.seq (.seq (.cnot 54 27) (.cnot 41 61)) (.seq (.cnot 29 30) (.cnot 11 34))) (.seq (.seq (.cnot 56 54) (.cnot 25 41)) (.seq (.cnot 13 29) (.cnot 59 11))))
private def asconLinear320MinCnot_s4_b12 : LProg := (.seq (.seq (.seq (.cnot 43 56) (.cnot 13 27)) (.seq (.cnot 53 41) (.cnot 59 54))) (.seq (.seq (.cnot 7 43) (.cnot 53 13)) (.seq (.cnot 59 29) (.cnot 25 7))))
private def asconLinear320MinCnot_s4_b13 : LProg := (.seq (.seq (.seq (.cnot 7 62) (.cnot 49 25)) (.seq (.cnot 21 7) (.cnot 35 49))) (.seq (.seq (.cnot 27 25) (.cnot 17 21)) (.seq (.cnot 53 49) (.cnot 4 25))))
private def asconLinear320MinCnot_s4_b14 : LProg := (.seq (.seq (.seq (.cnot 35 17) (.cnot 43 53)) (.seq (.cnot 44 21) (.cnot 34 25))) (.seq (.seq (.cnot 62 35) (.cnot 56 53)) (.seq (.cnot 3 21) (.cnot 43 62))))
private def asconLinear320MinCnot_s4_b15 : LProg := (.seq (.seq (.seq (.cnot 47 56) (.cnot 28 35)) (.seq (.cnot 60 53) (.cnot 59 43))) (.seq (.seq (.cnot 54 56) (.cnot 7 35)) (.seq (.cnot 16 47) (.cnot 3 53))))
private def asconLinear320MinCnot_s4_b16 : LProg := (.seq (.seq (.seq (.cnot 17 59) (.cnot 57 43)) (.seq (.cnot 27 56) (.cnot 14 7))) (.seq (.seq (.cnot 26 3) (.cnot 13 17)) (.seq (.cnot 11 43) (.cnot 54 59))))
private def asconLinear320MinCnot_s4_b17 : LProg := (.seq (.seq (.seq (.cnot 20 27) (.cnot 48 7)) (.seq (.cnot 6 56) (.cnot 41 13))) (.seq (.seq (.cnot 38 54) (.cnot 24 59)) (.seq (.cnot 49 17) (.cnot 34 43))))
private def asconLinear320MinCnot_s4_b18 : LProg := (.seq (.seq (.seq (.cnot 57 41) (.cnot 13 25)) (.seq (.cnot 22 38) (.cnot 63 17))) (.seq (.seq (.cnot 42 49) (.cnot 61 57)) (.seq (.cnot 29 13) (.cnot 62 41))))
private def asconLinear320MinCnot_s4_b19 : LProg := (.seq (.seq (.seq (.cnot 54 25) (.cnot 45 38)) (.seq (.cnot 6 17) (.cnot 46 61))) (.seq (.seq (.cnot 11 13) (.cnot 36 29)) (.seq (.cnot 32 62) (.cnot 27 57))))
private def asconLinear320MinCnot_s4_b20 : LProg := (.seq (.seq (.seq (.cnot 16 41) (.cnot 8 54)) (.seq (.cnot 40 17) (.cnot 9 46))) (.seq (.seq (.cnot 29 56) (.cnot 55 11)) (.seq (.cnot 1 61) (.cnot 50 57))))
private def asconLinear320MinCnot_s4_b21 : LProg := (.seq (.seq (.seq (.cnot 52 13) (.cnot 23 16)) (.seq (.cnot 39 41) (.cnot 31 54))) (.seq (.seq (.cnot 46 47) (.cnot 19 55)) (.seq (.cnot 9 29) (.cnot 48 11))))
private def asconLinear320MinCnot_s4_b22 : LProg := (.seq (.seq (.seq (.cnot 0 61) (.cnot 19 46)) (.seq (.cnot 30 29) (.cnot 1 55))) (.seq (.seq (.cnot 18 11) (.cnot 10 9)) (.seq (.cnot 61 43) (.cnot 57 47))))
private def asconLinear320MinCnot_s4_b23 : LProg := (.seq (.seq (.seq (.cnot 23 0) (.cnot 5 46)) (.seq (.cnot 10 19) (.cnot 33 30))) (.seq (.seq (.cnot 15 55) (.cnot 58 9)) (.seq (.cnot 24 1) (.cnot 2 29))))
private def asconLinear320MinCnot_s4_b24 : LProg := (.seq (.seq (.seq (.cnot 11 13) (.cnot 46 9)) (.seq (.cnot 33 19) (.cnot 22 30))) (.seq (.seq (.cnot 44 10) (.cnot 4 55)) (.seq (.cnot 12 5) (.cnot 13 38))))
private def asconLinear320MinCnot_s4_b25 : LProg := (.seq (.seq (.seq (.cnot 31 24) (.cnot 29 62)) (.seq (.cnot 15 30) (.cnot 32 46))) (.seq (.seq (.cnot 51 9) (.cnot 60 33)) (.seq (.cnot 14 10) (.cnot 5 49))))
private def asconLinear320MinCnot_s4_b26 : LProg := (.seq (.seq (.seq (.cnot 63 22) (.cnot 40 19)) (.seq (.cnot 45 4) (.cnot 35 9))) (.seq (.seq (.cnot 37 60) (.cnot 26 33)) (.seq (.cnot 51 44) (.cnot 39 32))))
private def asconLinear320MinCnot_s4_b27 : LProg := (.seq (.seq (.cnot 42 15) (.cnot 9 59)) (.seq (.cnot 8 15) (.cnot 37 10)))
def asconLinear320MinCnot_s4 : LinearCirc64 :=
  { prog := (.seq (.seq (.seq (.seq asconLinear320MinCnot_s4_b0 (.seq asconLinear320MinCnot_s4_b1 asconLinear320MinCnot_s4_b2)) (.seq (.seq asconLinear320MinCnot_s4_b3 asconLinear320MinCnot_s4_b4) (.seq asconLinear320MinCnot_s4_b5 asconLinear320MinCnot_s4_b6))) (.seq (.seq asconLinear320MinCnot_s4_b7 (.seq asconLinear320MinCnot_s4_b8 asconLinear320MinCnot_s4_b9)) (.seq (.seq asconLinear320MinCnot_s4_b10 asconLinear320MinCnot_s4_b11) (.seq asconLinear320MinCnot_s4_b12 asconLinear320MinCnot_s4_b13)))) (.seq (.seq (.seq asconLinear320MinCnot_s4_b14 (.seq asconLinear320MinCnot_s4_b15 asconLinear320MinCnot_s4_b16)) (.seq (.seq asconLinear320MinCnot_s4_b17 asconLinear320MinCnot_s4_b18) (.seq asconLinear320MinCnot_s4_b19 asconLinear320MinCnot_s4_b20))) (.seq (.seq asconLinear320MinCnot_s4_b21 (.seq asconLinear320MinCnot_s4_b22 asconLinear320MinCnot_s4_b23)) (.seq (.seq asconLinear320MinCnot_s4_b24 asconLinear320MinCnot_s4_b25) (.seq asconLinear320MinCnot_s4_b26 asconLinear320MinCnot_s4_b27)))))
    perm := [61, 15, 29, 21, 4, 12, 6, 7, 8, 47, 51, 52, 5, 20, 14, 30, 16, 59, 11, 33, 27, 28, 22, 0, 24, 62, 26, 25, 35, 56, 37, 54, 32, 19, 34, 49, 36, 10, 45, 41, 40, 18, 42, 50, 44, 38, 23, 1, 48, 3, 57, 58, 13, 53, 31, 46, 63, 43, 9, 2, 60, 55, 39, 17] }

def asconLinear320MinCnot : AsconLinear320 :=
  { s0 := asconLinear320MinCnot_s0, s1 := asconLinear320MinCnot_s1, s2 := asconLinear320MinCnot_s2, s3 := asconLinear320MinCnot_s3, s4 := asconLinear320MinCnot_s4 }

theorem asconLinear320MinCnot_correct :
    (∀ x : BitVec 64, permuteBits64 asconLinear320MinCnot.s0.perm (evalLinear64 asconLinear320MinCnot.s0.prog.toList x) = asconSigma0 x) ∧
    (∀ x : BitVec 64, permuteBits64 asconLinear320MinCnot.s1.perm (evalLinear64 asconLinear320MinCnot.s1.prog.toList x) = asconSigma1 x) ∧
    (∀ x : BitVec 64, permuteBits64 asconLinear320MinCnot.s2.perm (evalLinear64 asconLinear320MinCnot.s2.prog.toList x) = asconSigma2 x) ∧
    (∀ x : BitVec 64, permuteBits64 asconLinear320MinCnot.s3.perm (evalLinear64 asconLinear320MinCnot.s3.prog.toList x) = asconSigma3 x) ∧
    (∀ x : BitVec 64, permuteBits64 asconLinear320MinCnot.s4.perm (evalLinear64 asconLinear320MinCnot.s4.prog.toList x) = asconSigma4 x) :=
  ⟨checkLinear64Basis_sound asconLinear320MinCnot_s0 19 28 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide),
   checkLinear64Basis_sound asconLinear320MinCnot_s1 61 39 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide),
   checkLinear64Basis_sound asconLinear320MinCnot_s2 1 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide),
   checkLinear64Basis_sound asconLinear320MinCnot_s3 10 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide),
   checkLinear64Basis_sound asconLinear320MinCnot_s4 7 41 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)⟩

theorem asconLinear320MinCnot_metrics :
    asconLinear320MinCnot.wf = true ∧
    asconLinear320MinCnot.isStrictIdentity = false ∧
    asconLinear320MinCnot.totalCnot = 1065 ∧
    asconLinear320MinCnot.maxDepth = 66 ∧
    (asconLinear320MinCnot.s0.cnotCount = 217 ∧ asconLinear320MinCnot.s0.cnotDepth = 51) ∧
    (asconLinear320MinCnot.s1.cnotCount = 202 ∧ asconLinear320MinCnot.s1.cnotDepth = 49) ∧
    (asconLinear320MinCnot.s2.cnotCount = 202 ∧ asconLinear320MinCnot.s2.cnotDepth = 56) ∧
    (asconLinear320MinCnot.s3.cnotCount = 224 ∧ asconLinear320MinCnot.s3.cnotDepth = 66) ∧
    (asconLinear320MinCnot.s4.cnotCount = 220 ∧ asconLinear320MinCnot.s4.cnotDepth = 35) := by
  decide

end NistQuantum
