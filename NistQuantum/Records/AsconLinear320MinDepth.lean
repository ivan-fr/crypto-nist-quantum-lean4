import NistQuantum.Linear64

/-!
# Verified 320-Qubit NIST SP 800-232 ASCON Linear Layer: `ascon_linear_320_min_depth`

- Total CNOTs: `1163`, Max Depth: `24`, Strict $P = I$: `False`
- Synchronized bit-for-bit with `data/ascon_linear_320_min_depth.json` and `qasm/ascon_linear_320_min_depth.qasm`.
-/

namespace NistQuantum

private def asconLinear320MinDepth_s0_b0 : LProg := (.seq (.seq (.seq (.cnot 13 58) (.cnot 59 31)) (.seq (.cnot 28 0) (.cnot 10 55))) (.seq (.seq (.cnot 16 52) (.cnot 56 37)) (.seq (.cnot 62 34) (.cnot 1 46))))
private def asconLinear320MinDepth_s0_b1 : LProg := (.seq (.seq (.seq (.cnot 7 43) (.cnot 4 49)) (.seq (.cnot 45 63) (.cnot 11 2))) (.seq (.seq (.cnot 25 61) (.cnot 17 8)) (.seq (.cnot 13 49) (.cnot 59 40))))
private def asconLinear320MinDepth_s0_b2 : LProg := (.seq (.seq (.seq (.cnot 56 28) (.cnot 10 46)) (.seq (.cnot 16 61) (.cnot 62 43))) (.seq (.seq (.cnot 1 37) (.cnot 19 0)) (.seq (.cnot 7 52) (.cnot 22 58))))
private def asconLinear320MinDepth_s0_b3 : LProg := (.seq (.seq (.seq (.cnot 50 31) (.cnot 44 25)) (.seq (.cnot 53 34) (.cnot 32 13))) (.seq (.seq (.cnot 23 59) (.cnot 20 56)) (.seq (.cnot 35 16) (.cnot 29 10))))
private def asconLinear320MinDepth_s0_b4 : LProg := (.seq (.seq (.seq (.cnot 26 62) (.cnot 19 55)) (.seq (.cnot 4 40) (.cnot 47 28))) (.seq (.seq (.cnot 41 22) (.cnot 53 25)) (.seq (.cnot 51 23) (.cnot 48 29))))
private def asconLinear320MinDepth_s0_b5 : LProg := (.seq (.seq (.seq (.cnot 26 35) (.cnot 38 19)) (.seq (.cnot 41 13) (.cnot 50 22))) (.seq (.seq (.cnot 14 59) (.cnot 44 16)) (.seq (.cnot 17 62) (.cnot 8 53))))
private def asconLinear320MinDepth_s0_b6 : LProg := (.seq (.seq (.seq (.cnot 11 56) (.cnot 51 32)) (.seq (.cnot 48 20) (.cnot 54 26))) (.seq (.seq (.cnot 29 1) (.cnot 35 7)) (.seq (.cnot 38 10) (.cnot 47 19))))
private def asconLinear320MinDepth_s0_b7 : LProg := (.seq (.seq (.seq (.cnot 14 50) (.cnot 60 41)) (.seq (.cnot 45 17) (.cnot 23 4))) (.seq (.seq (.cnot 6 51) (.cnot 3 48)) (.seq (.cnot 57 38) (.cnot 9 54))))
private def asconLinear320MinDepth_s0_b8 : LProg := (.seq (.seq (.seq (.cnot 63 35) (.cnot 32 4)) (.seq (.cnot 2 47) (.cnot 5 41))) (.seq (.seq (.cnot 23 14) (.cnot 17 44)) (.seq (.cnot 20 1) (.cnot 45 26))))
private def asconLinear320MinDepth_s0_b9 : LProg := (.seq (.seq (.seq (.cnot 3 6) (.cnot 57 29)) (.seq (.cnot 8 63) (.cnot 2 38))) (.seq (.seq (.cnot 60 32) (.cnot 12 48)) (.seq (.cnot 15 51) (.cnot 5 50))))
private def asconLinear320MinDepth_s0_b10 : LProg := (.seq (.seq (.seq (.cnot 18 54) (.cnot 36 17)) (.seq (.cnot 42 23) (.cnot 35 53))) (.seq (.seq (.cnot 41 59) (.cnot 9 3)) (.seq (.cnot 12 57) (.cnot 21 2))))
private def asconLinear320MinDepth_s0_b11 : LProg := (.seq (.seq (.seq (.cnot 63 44) (.cnot 15 60)) (.seq (.cnot 24 5) (.cnot 27 8))) (.seq (.seq (.cnot 11 38) (.cnot 39 36)) (.seq (.cnot 29 47) (.cnot 32 50))))
private def asconLinear320MinDepth_s0_b12 : LProg := (.seq (.seq (.seq (.cnot 12 9) (.cnot 21 57)) (.seq (.cnot 18 63) (.cnot 24 60))) (.seq (.seq (.cnot 14 5) (.cnot 20 11)) (.seq (.cnot 45 8) (.cnot 38 56))))
private def asconLinear320MinDepth_s0_b13 : LProg := (.seq (.seq (.seq (.cnot 44 62) (.cnot 15 12)) (.seq (.cnot 18 21) (.cnot 33 14))) (.seq (.seq (.cnot 27 24) (.cnot 20 2)) (.seq (.cnot 30 11) (.cnot 42 45))))
private def asconLinear320MinDepth_s0_b14 : LProg := (.seq (.seq (.seq (.cnot 5 31) (.cnot 34 63)) (.seq (.cnot 56 28) (.cnot 47 9))) (.seq (.seq (.cnot 18 15) (.cnot 30 33)) (.seq (.cnot 39 20) (.cnot 31 12))))
private def asconLinear320MinDepth_s0_b15 : LProg := (.seq (.seq (.seq (.cnot 2 9) (.cnot 27 18)) (.seq (.cnot 53 15) (.cnot 50 12))) (.seq (.seq (.cnot 57 9) (.cnot 30 27)) (.seq (.cnot 21 18) (.cnot 63 15))))
private def asconLinear320MinDepth_s0_b16 : LProg := (.seq (.seq (.seq (.cnot 1 9) (.cnot 60 12)) (.seq (.cnot 39 30) (.cnot 24 18))) (.seq (.seq (.cnot 2 21) (.cnot 47 27)) (.seq (.cnot 7 15) (.cnot 40 12))))
private def asconLinear320MinDepth_s0_b17 : LProg := (.seq (.seq (.seq (.cnot 37 9) (.cnot 42 39)) (.seq (.cnot 36 30) (.cnot 5 18))) (.seq (.seq (.cnot 8 24) (.cnot 11 27)) (.seq (.cnot 56 21) (.cnot 43 15))))
private def asconLinear320MinDepth_s0_b18 : LProg := (.seq (.seq (.seq (.cnot 4 12) (.cnot 3 42)) (.seq (.cnot 28 36) (.cnot 33 30))) (.seq (.seq (.cnot 35 24) (.cnot 59 18)) (.seq (.cnot 50 39) (.cnot 46 27))))
private def asconLinear320MinDepth_s0_b19 : LProg := (.seq (.seq (.seq (.cnot 29 21) (.cnot 6 3)) (.seq (.cnot 45 42) (.cnot 53 30))) (.seq (.seq (.cnot 47 36) (.cnot 62 24)) (.seq (.cnot 59 39) (.cnot 50 33))))
private def asconLinear320MinDepth_s0_b20 : LProg := (.seq (.seq (.seq (.cnot 13 18) (.cnot 38 27)) (.seq (.cnot 46 21) (.cnot 31 6))) (.seq (.seq (.cnot 53 45) (.cnot 2 42)) (.seq (.cnot 63 3) (.cnot 14 33))))
private def asconLinear320MinDepth_s0_b21 : LProg := (.seq (.seq (.seq (.cnot 32 50) (.cnot 19 27)) (.seq (.cnot 16 24) (.cnot 49 18))) (.seq (.seq (.cnot 10 36) (.cnot 7 30)) (.seq (.cnot 13 39) (.cnot 37 21))))
private def asconLinear320MinDepth_s0_b22 : LProg := (.seq (.seq (.seq (.cnot 29 47) (.cnot 5 31)) (.seq (.cnot 28 42) (.cnot 8 63))) (.seq (.seq (.cnot 51 6) (.cnot 62 3)) (.seq (.cnot 11 2) (.cnot 35 53))))
private def asconLinear320MinDepth_s0_b23 : LProg := (.seq (.seq (.seq (.cnot 58 33) (.cnot 34 45)) (.seq (.cnot 32 18) (.cnot 10 21))) (.seq (.seq (.cnot 0 36) (.cnot 23 39)) (.seq (.cnot 55 27) (.cnot 43 24))))
private def asconLinear320MinDepth_s0_b24 : LProg := (.seq (.seq (.seq (.cnot 61 30) (.cnot 56 28)) (.seq (.cnot 59 6) (.cnot 14 5))) (.seq (.seq (.cnot 25 3) (.cnot 62 45)) (.seq (.cnot 26 35) (.cnot 55 36))))
private def asconLinear320MinDepth_s0_b25 : LProg := (.seq (.seq (.seq (.cnot 52 24) (.cnot 44 30)) (.seq (.cnot 19 42) (.cnot 17 8))) (.seq (.seq (.cnot 34 63) (.cnot 22 33)) (.seq (.cnot 20 11) (.cnot 40 18))))
private def asconLinear320MinDepth_s0_b26 : LProg := (.seq (.seq (.seq (.cnot 31 39) (.cnot 1 27)) (.seq (.cnot 22 6) (.cnot 26 3))) (.seq (.seq (.cnot 44 62) (.cnot 16 45)) (.seq (.cnot 58 39) (.cnot 28 9))))
private def asconLinear320MinDepth_s0_b27 : LProg := (.seq (.seq (.seq (.cnot 25 30) (.cnot 49 33)) (.seq (.cnot 48 42) (.cnot 38 56))) (.seq (.seq (.cnot 23 14) (.cnot 20 36)) (.seq (.cnot 41 59) (.cnot 54 3))))
private def asconLinear320MinDepth_s0_b28 : LProg := (.seq (.seq (.seq (.cnot 60 6) (.cnot 4 33)) (.seq (.cnot 17 30) (.cnot 61 45))) (.seq (.seq (.cnot 57 42) (.cnot 6 39)) (.seq (.cnot 0 42) (.cnot 52 30))))
private def asconLinear320MinDepth_s0_b29 : LProg := (.seq (.cnot 3 45) (.cnot 41 33))
def asconLinear320MinDepth_s0 : LinearCirc64 :=
  { prog := (.seq (.seq (.seq (.seq asconLinear320MinDepth_s0_b0 (.seq asconLinear320MinDepth_s0_b1 asconLinear320MinDepth_s0_b2)) (.seq (.seq asconLinear320MinDepth_s0_b3 asconLinear320MinDepth_s0_b4) (.seq asconLinear320MinDepth_s0_b5 asconLinear320MinDepth_s0_b6))) (.seq (.seq (.seq asconLinear320MinDepth_s0_b7 asconLinear320MinDepth_s0_b8) (.seq asconLinear320MinDepth_s0_b9 asconLinear320MinDepth_s0_b10)) (.seq (.seq asconLinear320MinDepth_s0_b11 asconLinear320MinDepth_s0_b12) (.seq asconLinear320MinDepth_s0_b13 asconLinear320MinDepth_s0_b14)))) (.seq (.seq (.seq asconLinear320MinDepth_s0_b15 (.seq asconLinear320MinDepth_s0_b16 asconLinear320MinDepth_s0_b17)) (.seq (.seq asconLinear320MinDepth_s0_b18 asconLinear320MinDepth_s0_b19) (.seq asconLinear320MinDepth_s0_b20 asconLinear320MinDepth_s0_b21))) (.seq (.seq (.seq asconLinear320MinDepth_s0_b22 asconLinear320MinDepth_s0_b23) (.seq asconLinear320MinDepth_s0_b24 asconLinear320MinDepth_s0_b25)) (.seq (.seq asconLinear320MinDepth_s0_b26 asconLinear320MinDepth_s0_b27) (.seq asconLinear320MinDepth_s0_b28 asconLinear320MinDepth_s0_b29)))))
    perm := [0, 1, 2, 6, 4, 5, 3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 19, 20, 18, 22, 23, 24, 25, 26, 27, 28, 29, 33, 31, 32, 30, 34, 35, 36, 37, 38, 39, 40, 41, 45, 43, 44, 42, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] }

private def asconLinear320MinDepth_s1_b0 : LProg := (.seq (.seq (.seq (.cnot 56 14) (.cnot 48 6)) (.seq (.cnot 12 34) (.cnot 60 18))) (.seq (.seq (.cnot 36 58) (.cnot 8 30)) (.seq (.cnot 21 24) (.cnot 20 42))))
private def asconLinear320MinDepth_s1_b1 : LProg := (.seq (.seq (.seq (.cnot 16 38) (.cnot 28 50)) (.seq (.cnot 32 54) (.cnot 5 2))) (.seq (.seq (.cnot 4 26) (.cnot 43 46)) (.seq (.cnot 52 10) (.cnot 40 62))))
private def asconLinear320MinDepth_s1_b2 : LProg := (.seq (.seq (.seq (.cnot 0 22) (.cnot 53 56)) (.seq (.cnot 45 48) (.cnot 9 12))) (.seq (.seq (.cnot 57 60) (.cnot 33 36)) (.seq (.cnot 5 8) (.cnot 24 63))))
private def asconLinear320MinDepth_s1_b3 : LProg := (.seq (.seq (.seq (.cnot 17 20) (.cnot 13 16)) (.seq (.cnot 25 28) (.cnot 29 32))) (.seq (.seq (.cnot 43 4) (.cnot 44 2)) (.seq (.cnot 49 52) (.cnot 41 38))))
private def asconLinear320MinDepth_s1_b4 : LProg := (.seq (.seq (.seq (.cnot 37 40) (.cnot 21 18)) (.seq (.cnot 61 0) (.cnot 1 62))) (.seq (.seq (.cnot 56 31) (.cnot 45 42)) (.seq (.cnot 57 54) (.cnot 48 23))))
private def asconLinear320MinDepth_s1_b5 : LProg := (.seq (.seq (.seq (.cnot 12 51) (.cnot 36 11)) (.seq (.cnot 43 24) (.cnot 17 14))) (.seq (.seq (.cnot 16 55) (.cnot 28 3)) (.seq (.cnot 32 7) (.cnot 41 44))))
private def asconLinear320MinDepth_s1_b6 : LProg := (.seq (.seq (.seq (.cnot 8 47) (.cnot 60 35)) (.seq (.cnot 20 59) (.cnot 52 27))) (.seq (.seq (.cnot 29 26) (.cnot 40 15)) (.seq (.cnot 33 30) (.cnot 46 21))))
private def asconLinear320MinDepth_s1_b7 : LProg := (.seq (.seq (.seq (.cnot 53 50) (.cnot 9 6)) (.seq (.cnot 0 39) (.cnot 61 58))) (.seq (.seq (.cnot 1 4) (.cnot 13 10)) (.seq (.cnot 37 34) (.cnot 25 22))))
private def asconLinear320MinDepth_s1_b8 : LProg := (.seq (.seq (.seq (.cnot 12 56) (.cnot 43 57)) (.seq (.cnot 36 5) (.cnot 28 48))) (.seq (.seq (.cnot 52 41) (.cnot 37 32)) (.seq (.cnot 40 29) (.cnot 1 20))))
private def asconLinear320MinDepth_s1_b9 : LProg := (.seq (.seq (.seq (.cnot 44 19) (.cnot 24 49)) (.seq (.cnot 12 45) (.cnot 16 36))) (.seq (.seq (.cnot 28 43) (.cnot 52 8)) (.seq (.cnot 40 60) (.cnot 0 44))))
private def asconLinear320MinDepth_s1_b10 : LProg := (.seq (.seq (.seq (.cnot 48 9) (.cnot 24 61)) (.seq (.cnot 37 57) (.cnot 28 12))) (.seq (.seq (.cnot 20 43) (.cnot 8 33)) (.seq (.cnot 60 41) (.cnot 48 29))))
private def asconLinear320MinDepth_s1_b11 : LProg := (.seq (.seq (.seq (.cnot 1 45) (.cnot 36 17)) (.seq (.cnot 28 17) (.cnot 12 16))) (.seq (.seq (.cnot 20 40) (.cnot 0 8)) (.seq (.cnot 52 28) (.cnot 32 12))))
private def asconLinear320MinDepth_s1_b12 : LProg := (.seq (.seq (.seq (.cnot 32 52) (.cnot 20 12)) (.seq (.cnot 0 28) (.cnot 46 32))) (.seq (.seq (.cnot 53 20) (.cnot 48 0)) (.seq (.cnot 60 46) (.cnot 48 20))))
private def asconLinear320MinDepth_s1_b13 : LProg := (.seq (.seq (.seq (.cnot 8 53) (.cnot 1 32)) (.seq (.cnot 61 0) (.cnot 48 60))) (.seq (.seq (.cnot 8 0) (.cnot 1 20)) (.seq (.cnot 37 32) (.cnot 21 46))))
private def asconLinear320MinDepth_s1_b14 : LProg := (.seq (.seq (.seq (.cnot 36 48) (.cnot 13 8)) (.seq (.cnot 24 60) (.cnot 56 1))) (.seq (.seq (.cnot 41 0) (.cnot 9 20)) (.seq (.cnot 7 32) (.cnot 24 13))))
private def asconLinear320MinDepth_s1_b15 : LProg := (.seq (.seq (.seq (.cnot 61 36) (.cnot 37 56)) (.seq (.cnot 16 48) (.cnot 44 8))) (.seq (.seq (.cnot 25 1) (.cnot 60 0)) (.seq (.cnot 59 20) (.cnot 4 32))))
private def asconLinear320MinDepth_s1_b16 : LProg := (.seq (.seq (.seq (.cnot 24 36) (.cnot 37 13)) (.seq (.cnot 5 61) (.cnot 25 44))) (.seq (.seq (.cnot 29 60) (.cnot 33 8)) (.seq (.cnot 45 1) (.cnot 47 0))))
private def asconLinear320MinDepth_s1_b17 : LProg := (.seq (.seq (.seq (.cnot 23 48) (.cnot 52 24)) (.seq (.cnot 16 37) (.cnot 25 5))) (.seq (.seq (.cnot 36 61) (.cnot 49 60)) (.seq (.cnot 31 1) (.cnot 19 8))))
private def asconLinear320MinDepth_s1_b18 : LProg := (.seq (.seq (.seq (.cnot 12 52) (.cnot 17 37)) (.seq (.cnot 43 25) (.cnot 13 24))) (.seq (.seq (.cnot 35 60) (.cnot 11 5)) (.seq (.cnot 52 16) (.cnot 43 12))))
private def asconLinear320MinDepth_s1_b19 : LProg := (.seq (.seq (.seq (.cnot 28 25) (.cnot 37 48)) (.seq (.cnot 36 17) (.cnot 57 13))) (.seq (.seq (.cnot 10 24) (.cnot 16 25)) (.seq (.cnot 28 52) (.cnot 29 43))))
private def asconLinear320MinDepth_s1_b20 : LProg := (.seq (.seq (.seq (.cnot 56 37) (.cnot 58 36)) (.seq (.cnot 54 12) (.cnot 24 60))) (.seq (.seq (.cnot 3 17) (.cnot 63 13)) (.seq (.cnot 53 28) (.cnot 41 16))))
private def asconLinear320MinDepth_s1_b21 : LProg := (.seq (.seq (.seq (.cnot 44 25) (.cnot 9 29)) (.seq (.cnot 40 43) (.cnot 45 52))) (.seq (.seq (.cnot 34 56) (.cnot 14 37)) (.seq (.cnot 57 12) (.cnot 36 8))))
private def asconLinear320MinDepth_s1_b22 : LProg := (.seq (.seq (.seq (.cnot 7 24) (.cnot 46 41)) (.seq (.cnot 33 53) (.cnot 40 16))) (.seq (.seq (.cnot 61 25) (.cnot 26 43)) (.seq (.cnot 42 52) (.cnot 22 44))))
private def asconLinear320MinDepth_s1_b23 : LProg := (.seq (.seq (.seq (.cnot 50 28) (.cnot 6 9)) (.seq (.cnot 56 20) (.cnot 12 29))) (.seq (.seq (.cnot 55 36) (.cnot 51 45)) (.seq (.cnot 62 40) (.cnot 18 46))))
private def asconLinear320MinDepth_s1_b24 : LProg := (.seq (.seq (.seq (.cnot 2 25) (.cnot 30 33)) (.seq (.cnot 4 43) (.cnot 38 16))) (.seq (.seq (.cnot 28 5) (.cnot 9 1)) (.seq (.cnot 37 53) (.cnot 49 61))))
private def asconLinear320MinDepth_s1_b25 : LProg := (.seq (.seq (.seq (.cnot 52 17) (.cnot 44 0)) (.seq (.cnot 15 29) (.cnot 51 12))) (.seq (.seq (.cnot 27 41) (.cnot 31 56)) (.seq (.cnot 16 13) (.cnot 40 48))))
private def asconLinear320MinDepth_s1_b26 : LProg := (.seq (.seq (.seq (.cnot 46 57) (.cnot 43 45)) (.seq (.cnot 25 41) (.cnot 33 61))) (.seq (.seq (.cnot 11 37) (.cnot 19 44)) (.seq (.cnot 3 9) (.cnot 21 49))))
private def asconLinear320MinDepth_s1_b27 : LProg := (.seq (.seq (.seq (.cnot 39 52) (.cnot 47 28)) (.seq (.cnot 27 33) (.cnot 55 61))) (.seq (.seq (.cnot 15 46) (.cnot 39 53)) (.seq (.cnot 23 43) (.cnot 63 25))))
private def asconLinear320MinDepth_s1_b28 : LProg := (.seq (.cnot 59 40) (.cnot 35 16))
def asconLinear320MinDepth_s1 : LinearCirc64 :=
  { prog := (.seq (.seq (.seq (.seq asconLinear320MinDepth_s1_b0 (.seq asconLinear320MinDepth_s1_b1 asconLinear320MinDepth_s1_b2)) (.seq (.seq asconLinear320MinDepth_s1_b3 asconLinear320MinDepth_s1_b4) (.seq asconLinear320MinDepth_s1_b5 asconLinear320MinDepth_s1_b6))) (.seq (.seq asconLinear320MinDepth_s1_b7 (.seq asconLinear320MinDepth_s1_b8 asconLinear320MinDepth_s1_b9)) (.seq (.seq asconLinear320MinDepth_s1_b10 asconLinear320MinDepth_s1_b11) (.seq asconLinear320MinDepth_s1_b12 asconLinear320MinDepth_s1_b13)))) (.seq (.seq (.seq asconLinear320MinDepth_s1_b14 (.seq asconLinear320MinDepth_s1_b15 asconLinear320MinDepth_s1_b16)) (.seq (.seq asconLinear320MinDepth_s1_b17 asconLinear320MinDepth_s1_b18) (.seq asconLinear320MinDepth_s1_b19 asconLinear320MinDepth_s1_b20))) (.seq (.seq (.seq asconLinear320MinDepth_s1_b21 asconLinear320MinDepth_s1_b22) (.seq asconLinear320MinDepth_s1_b23 asconLinear320MinDepth_s1_b24)) (.seq (.seq asconLinear320MinDepth_s1_b25 asconLinear320MinDepth_s1_b26) (.seq asconLinear320MinDepth_s1_b27 asconLinear320MinDepth_s1_b28)))))
    perm := [39, 62, 25, 17, 4, 2, 9, 32, 47, 6, 24, 5, 51, 10, 37, 29, 55, 14, 46, 8, 59, 18, 44, 48, 63, 22, 43, 41, 3, 26, 33, 1, 7, 30, 56, 60, 11, 34, 16, 53, 15, 38, 52, 57, 19, 42, 21, 0, 23, 49, 28, 45, 27, 50, 12, 61, 31, 54, 36, 20, 35, 58, 40, 13] }

private def asconLinear320MinDepth_s2_b0 : LProg := (.seq (.seq (.seq (.cnot 52 58) (.cnot 60 2)) (.seq (.cnot 25 26) (.cnot 24 30))) (.seq (.seq (.cnot 12 18) (.cnot 48 54)) (.seq (.cnot 38 32) (.cnot 10 4))))
private def asconLinear320MinDepth_s2_b1 : LProg := (.seq (.seq (.seq (.cnot 0 6) (.cnot 40 46)) (.seq (.cnot 22 16) (.cnot 50 44))) (.seq (.seq (.cnot 29 34) (.cnot 57 56)) (.seq (.cnot 19 20) (.cnot 36 42))))
private def asconLinear320MinDepth_s2_b2 : LProg := (.seq (.seq (.seq (.cnot 9 14) (.cnot 57 52)) (.seq (.cnot 1 60) (.cnot 26 31))) (.seq (.seq (.cnot 29 24) (.cnot 17 12)) (.seq (.cnot 53 48) (.cnot 37 38))))
private def asconLinear320MinDepth_s2_b3 : LProg := (.seq (.seq (.seq (.cnot 9 10) (.cnot 5 0)) (.seq (.cnot 45 40) (.cnot 21 22))) (.seq (.seq (.cnot 49 50) (.cnot 62 56)) (.seq (.cnot 61 2) (.cnot 41 36))))
private def asconLinear320MinDepth_s2_b4 : LProg := (.seq (.seq (.seq (.cnot 8 14) (.cnot 25 20)) (.seq (.cnot 28 34) (.cnot 13 18))) (.seq (.seq (.cnot 33 32) (.cnot 52 51)) (.seq (.cnot 60 59) (.cnot 29 26))))
private def asconLinear320MinDepth_s2_b5 : LProg := (.seq (.seq (.seq (.cnot 24 23) (.cnot 12 11)) (.seq (.cnot 48 47) (.cnot 49 54))) (.seq (.seq (.cnot 53 58) (.cnot 38 43)) (.seq (.cnot 0 63) (.cnot 40 39))))
private def asconLinear320MinDepth_s2_b6 : LProg := (.seq (.seq (.seq (.cnot 50 57) (.cnot 61 62)) (.seq (.cnot 45 44) (.cnot 9 19))) (.seq (.seq (.cnot 41 46) (.cnot 1 6)) (.seq (.cnot 13 8) (.cnot 36 35))))
private def asconLinear320MinDepth_s2_b7 : LProg := (.seq (.seq (.seq (.cnot 37 42) (.cnot 17 16)) (.seq (.cnot 25 30) (.cnot 22 27))) (.seq (.seq (.cnot 5 4) (.cnot 10 15)) (.seq (.cnot 33 28) (.cnot 40 60))))
private def asconLinear320MinDepth_s2_b8 : LProg := (.seq (.seq (.seq (.cnot 22 29) (.cnot 10 24)) (.seq (.cnot 50 53) (.cnot 0 12))) (.seq (.seq (.cnot 37 48) (.cnot 41 61)) (.seq (.cnot 36 45) (.cnot 8 19))))
private def asconLinear320MinDepth_s2_b9 : LProg := (.seq (.seq (.seq (.cnot 13 25) (.cnot 62 3)) (.seq (.cnot 40 49) (.cnot 50 55))) (.seq (.seq (.cnot 48 60) (.cnot 41 52)) (.seq (.cnot 29 38) (.cnot 24 0))))
private def asconLinear320MinDepth_s2_b10 : LProg := (.seq (.seq (.seq (.cnot 37 61) (.cnot 1 12)) (.seq (.cnot 8 7) (.cnot 22 17))) (.seq (.seq (.cnot 33 45) (.cnot 62 57)) (.seq (.cnot 10 5) (.cnot 40 52))))
private def asconLinear320MinDepth_s2_b11 : LProg := (.seq (.seq (.seq (.cnot 33 50) (.cnot 0 9)) (.seq (.cnot 36 48) (.cnot 37 49))) (.seq (.seq (.cnot 26 41) (.cnot 1 53)) (.seq (.cnot 24 38) (.cnot 22 28))))
private def asconLinear320MinDepth_s2_b12 : LProg := (.seq (.seq (.seq (.cnot 62 5) (.cnot 10 25)) (.seq (.cnot 29 40) (.cnot 13 1))) (.seq (.seq (.cnot 9 37) (.cnot 24 36)) (.seq (.cnot 33 26) (.cnot 10 17))))
private def asconLinear320MinDepth_s2_b13 : LProg := (.seq (.seq (.seq (.cnot 50 29) (.cnot 24 26)) (.seq (.cnot 22 37) (.cnot 13 36))) (.seq (.seq (.cnot 9 50) (.cnot 21 24)) (.seq (.cnot 1 29) (.cnot 8 50))))
private def asconLinear320MinDepth_s2_b14 : LProg := (.seq (.seq (.seq (.cnot 13 9) (.cnot 57 21)) (.seq (.cnot 22 8) (.cnot 29 13))) (.seq (.seq (.cnot 24 9) (.cnot 48 21)) (.seq (.cnot 26 22) (.cnot 38 13))))
private def asconLinear320MinDepth_s2_b15 : LProg := (.seq (.seq (.seq (.cnot 33 24) (.cnot 62 8)) (.seq (.cnot 50 29) (.cnot 5 21))) (.seq (.seq (.cnot 13 26) (.cnot 10 24)) (.seq (.cnot 48 50) (.cnot 37 33))))
private def asconLinear320MinDepth_s2_b16 : LProg := (.seq (.seq (.seq (.cnot 1 62) (.cnot 17 29)) (.seq (.cnot 59 21) (.cnot 1 13))) (.seq (.seq (.cnot 50 37) (.cnot 0 10)) (.seq (.cnot 53 26) (.cnot 19 29))))
private def asconLinear320MinDepth_s2_b17 : LProg := (.seq (.seq (.seq (.cnot 24 21) (.cnot 42 48)) (.seq (.cnot 3 62) (.cnot 1 10))) (.seq (.seq (.cnot 50 21) (.cnot 38 0)) (.seq (.cnot 36 13) (.cnot 8 37))))
private def asconLinear320MinDepth_s2_b18 : LProg := (.seq (.seq (.seq (.cnot 41 26) (.cnot 14 19)) (.seq (.cnot 55 53) (.cnot 9 1))) (.seq (.seq (.cnot 38 50) (.cnot 10 29)) (.seq (.cnot 57 37) (.cnot 40 0))))
private def asconLinear320MinDepth_s2_b19 : LProg := (.seq (.seq (.seq (.cnot 17 8) (.cnot 25 36)) (.seq (.cnot 33 9) (.cnot 60 50))) (.seq (.seq (.cnot 22 38) (.cnot 12 10)) (.seq (.cnot 52 0) (.cnot 5 8))))
private def asconLinear320MinDepth_s2_b20 : LProg := (.seq (.seq (.seq (.cnot 45 37) (.cnot 56 57)) (.seq (.cnot 30 36) (.cnot 11 1))) (.seq (.seq (.cnot 40 50) (.cnot 61 33)) (.seq (.cnot 12 1) (.cnot 18 10))))
private def asconLinear320MinDepth_s2_b21 : LProg := (.seq (.seq (.seq (.cnot 58 0) (.cnot 32 38)) (.seq (.cnot 4 5) (.cnot 24 9))) (.seq (.seq (.cnot 54 60) (.cnot 47 37)) (.seq (.cnot 7 8) (.cnot 13 50))))
private def asconLinear320MinDepth_s2_b22 : LProg := (.seq (.seq (.seq (.cnot 22 33) (.cnot 52 61)) (.seq (.cnot 6 12) (.cnot 26 0))) (.seq (.seq (.cnot 34 40) (.cnot 49 60)) (.seq (.cnot 38 9) (.cnot 41 33))))
private def asconLinear320MinDepth_s2_b23 : LProg := (.seq (.seq (.seq (.cnot 50 21) (.cnot 17 22)) (.seq (.cnot 46 52) (.cnot 49 61))) (.seq (.seq (.cnot 45 13) (.cnot 28 40)) (.seq (.cnot 60 53) (.cnot 12 8))))
private def asconLinear320MinDepth_s2_b24 : LProg := (.seq (.seq (.seq (.cnot 25 9) (.cnot 48 26)) (.seq (.cnot 31 38) (.cnot 16 17))) (.seq (.seq (.cnot 44 13) (.cnot 33 50)) (.seq (.cnot 29 22) (.cnot 57 61))))
private def asconLinear320MinDepth_s2_b25 : LProg := (.seq (.seq (.seq (.cnot 52 37) (.cnot 40 45)) (.seq (.cnot 0 21) (.cnot 36 41))) (.seq (.seq (.cnot 47 48) (.cnot 19 25)) (.seq (.cnot 59 60) (.cnot 27 9))))
private def asconLinear320MinDepth_s2_b26 : LProg := (.seq (.seq (.seq (.cnot 43 26) (.cnot 39 49)) (.seq (.cnot 11 12) (.cnot 2 50))) (.seq (.seq (.cnot 24 22) (.cnot 5 33)) (.seq (.cnot 10 29) (.cnot 17 1))))
private def asconLinear320MinDepth_s2_b27 : LProg := (.seq (.seq (.seq (.cnot 13 49) (.cnot 35 36)) (.seq (.cnot 55 57) (.cnot 51 52))) (.seq (.seq (.cnot 15 25) (.cnot 63 0)) (.seq (.cnot 31 41) (.cnot 39 40))))
private def asconLinear320MinDepth_s2_b28 : LProg := (.seq (.seq (.seq (.cnot 28 24) (.cnot 50 62)) (.seq (.cnot 43 13) (.cnot 3 5))) (.seq (.seq (.cnot 20 25) (.cnot 35 45)) (.seq (.cnot 51 61) (.cnot 63 33))))
private def asconLinear320MinDepth_s2_b29 : LProg := (.seq (.seq (.cnot 15 17) (.seq (.cnot 23 10) (.cnot 7 50))) (.seq (.cnot 27 28) (.seq (.cnot 20 22) (.cnot 23 24))))
def asconLinear320MinDepth_s2 : LinearCirc64 :=
  { prog := (.seq (.seq (.seq (.seq asconLinear320MinDepth_s2_b0 (.seq asconLinear320MinDepth_s2_b1 asconLinear320MinDepth_s2_b2)) (.seq (.seq asconLinear320MinDepth_s2_b3 asconLinear320MinDepth_s2_b4) (.seq asconLinear320MinDepth_s2_b5 asconLinear320MinDepth_s2_b6))) (.seq (.seq (.seq asconLinear320MinDepth_s2_b7 asconLinear320MinDepth_s2_b8) (.seq asconLinear320MinDepth_s2_b9 asconLinear320MinDepth_s2_b10)) (.seq (.seq asconLinear320MinDepth_s2_b11 asconLinear320MinDepth_s2_b12) (.seq asconLinear320MinDepth_s2_b13 asconLinear320MinDepth_s2_b14)))) (.seq (.seq (.seq asconLinear320MinDepth_s2_b15 (.seq asconLinear320MinDepth_s2_b16 asconLinear320MinDepth_s2_b17)) (.seq (.seq asconLinear320MinDepth_s2_b18 asconLinear320MinDepth_s2_b19) (.seq asconLinear320MinDepth_s2_b20 asconLinear320MinDepth_s2_b21))) (.seq (.seq (.seq asconLinear320MinDepth_s2_b22 asconLinear320MinDepth_s2_b23) (.seq asconLinear320MinDepth_s2_b24 asconLinear320MinDepth_s2_b25)) (.seq (.seq asconLinear320MinDepth_s2_b26 asconLinear320MinDepth_s2_b27) (.seq asconLinear320MinDepth_s2_b28 asconLinear320MinDepth_s2_b29)))))
    perm := [6, 50, 62, 5, 4, 12, 8, 7, 14, 15, 1, 11, 18, 19, 25, 17, 16, 10, 29, 20, 22, 27, 24, 23, 30, 31, 9, 28, 34, 36, 41, 38, 32, 40, 45, 35, 42, 43, 49, 39, 46, 48, 26, 13, 44, 52, 37, 47, 54, 55, 61, 51, 58, 60, 53, 57, 56, 0, 21, 59, 2, 3, 33, 63] }

private def asconLinear320MinDepth_s3_b0 : LProg := (.seq (.seq (.seq (.cnot 11 18) (.cnot 39 46)) (.seq (.cnot 16 9) (.cnot 61 4))) (.seq (.seq (.cnot 53 60) (.cnot 28 8)) (.seq (.cnot 52 45) (.cnot 2 19))))
private def asconLinear320MinDepth_s3_b1 : LProg := (.seq (.seq (.seq (.cnot 38 31) (.cnot 15 32)) (.seq (.cnot 20 10) (.cnot 30 23))) (.seq (.seq (.cnot 7 17) (.cnot 13 3)) (.seq (.cnot 40 57) (.cnot 51 44))))
private def asconLinear320MinDepth_s3_b2 : LProg := (.seq (.seq (.seq (.cnot 54 0) (.cnot 56 39)) (.seq (.cnot 28 11) (.cnot 26 16))) (.seq (.seq (.cnot 14 61) (.cnot 6 53)) (.seq (.cnot 62 52) (.cnot 2 59))))
private def asconLinear320MinDepth_s3_b3 : LProg := (.seq (.seq (.seq (.cnot 1 18) (.cnot 48 38)) (.seq (.cnot 29 46) (.cnot 21 31))) (.seq (.seq (.cnot 24 17) (.cnot 13 23)) (.seq (.cnot 25 32) (.cnot 20 3))))
private def asconLinear320MinDepth_s3_b4 : LProg := (.seq (.seq (.seq (.cnot 10 27) (.cnot 40 30)) (.seq (.cnot 43 60) (.cnot 12 19))) (.seq (.seq (.cnot 22 15) (.cnot 35 45)) (.seq (.cnot 42 8) (.cnot 50 57))))
private def asconLinear320MinDepth_s3_b5 : LProg := (.seq (.seq (.seq (.cnot 51 4) (.cnot 34 44)) (.seq (.cnot 54 37) (.cnot 1 28))) (.seq (.seq (.cnot 39 59) (.cnot 36 26)) (.seq (.cnot 52 5) (.cnot 16 33))))
private def asconLinear320MinDepth_s3_b6 : LProg := (.seq (.seq (.seq (.cnot 48 14) (.cnot 61 0)) (.seq (.cnot 43 13) (.cnot 12 62))) (.seq (.seq (.cnot 11 21) (.cnot 34 24)) (.seq (.cnot 40 20) (.cnot 50 10))))
private def asconLinear320MinDepth_s3_b7 : LProg := (.seq (.seq (.seq (.cnot 30 37) (.cnot 22 29)) (.seq (.cnot 35 25) (.cnot 38 55))) (.seq (.seq (.cnot 53 63) (.cnot 39 49)) (.seq (.cnot 48 1) (.cnot 36 6))))
private def asconLinear320MinDepth_s3_b8 : LProg := (.seq (.seq (.seq (.cnot 52 15) (.cnot 12 29)) (.seq (.cnot 43 16) (.cnot 61 7))) (.seq (.seq (.cnot 22 2) (.cnot 24 41)) (.seq (.cnot 30 47) (.cnot 42 25))))
private def asconLinear320MinDepth_s3_b9 : LProg := (.seq (.seq (.seq (.cnot 10 51) (.cnot 34 14)) (.seq (.cnot 53 13) (.cnot 54 20))) (.seq (.seq (.cnot 22 39) (.cnot 36 2)) (.seq (.cnot 11 48) (.cnot 43 26))))
private def asconLinear320MinDepth_s3_b10 : LProg := (.seq (.seq (.seq (.cnot 40 61) (.cnot 50 30)) (.seq (.cnot 42 62) (.cnot 1 58))) (.seq (.seq (.cnot 6 56) (.cnot 28 34)) (.seq (.cnot 53 9) (.cnot 12 36))))
private def asconLinear320MinDepth_s3_b11 : LProg := (.seq (.seq (.seq (.cnot 39 52) (.cnot 40 43)) (.seq (.cnot 38 11) (.cnot 50 16))) (.seq (.seq (.cnot 42 22) (.cnot 28 61)) (.seq (.cnot 53 30) (.cnot 38 12))))
private def asconLinear320MinDepth_s3_b12 : LProg := (.seq (.seq (.seq (.cnot 24 11) (.cnot 52 35)) (.seq (.cnot 36 40) (.cnot 28 50))) (.seq (.seq (.cnot 6 22) (.cnot 38 39)) (.seq (.cnot 10 24) (.cnot 48 52))))
private def asconLinear320MinDepth_s3_b13 : LProg := (.seq (.seq (.seq (.cnot 40 50) (.cnot 6 43)) (.seq (.cnot 28 38) (.cnot 24 36))) (.seq (.seq (.cnot 6 10) (.cnot 38 42)) (.seq (.cnot 52 24) (.cnot 12 6))))
private def asconLinear320MinDepth_s3_b14 : LProg := (.seq (.seq (.seq (.cnot 53 28) (.cnot 50 38)) (.seq (.cnot 1 52) (.cnot 54 6))) (.seq (.seq (.cnot 36 50) (.cnot 12 1)) (.seq (.cnot 38 6) (.cnot 48 36))))
private def asconLinear320MinDepth_s3_b15 : LProg := (.seq (.seq (.seq (.cnot 53 12) (.cnot 61 50)) (.seq (.cnot 42 1) (.cnot 20 6))) (.seq (.seq (.cnot 54 48) (.cnot 10 53)) (.seq (.cnot 24 36) (.cnot 0 61))))
private def asconLinear320MinDepth_s3_b16 : LProg := (.seq (.seq (.seq (.cnot 39 12) (.cnot 62 1)) (.seq (.cnot 3 6) (.cnot 28 54))) (.seq (.seq (.cnot 24 10) (.cnot 34 61)) (.seq (.cnot 46 12) (.cnot 2 36))))
private def asconLinear320MinDepth_s3_b17 : LProg := (.seq (.seq (.seq (.cnot 14 48) (.cnot 13 53)) (.seq (.cnot 7 0) (.cnot 38 28))) (.seq (.seq (.cnot 51 24) (.cnot 30 54)) (.seq (.cnot 39 10) (.cnot 29 12))))
private def asconLinear320MinDepth_s3_b18 : LProg := (.seq (.seq (.seq (.cnot 59 36) (.cnot 43 53)) (.seq (.cnot 44 48) (.cnot 34 54))) (.seq (.seq (.cnot 51 38) (.cnot 52 24)) (.seq (.cnot 11 10) (.cnot 35 39))))
private def asconLinear320MinDepth_s3_b19 : LProg := (.seq (.seq (.seq (.cnot 22 28) (.cnot 23 30)) (.seq (.cnot 36 62) (.cnot 3 53))) (.seq (.seq (.cnot 49 59) (.cnot 40 38)) (.seq (.cnot 54 51) (.cnot 35 52))))
private def asconLinear320MinDepth_s3_b20 : LProg := (.seq (.seq (.seq (.cnot 22 10) (.cnot 45 39)) (.seq (.cnot 14 34) (.cnot 42 28))) (.seq (.seq (.cnot 16 30) (.cnot 41 24)) (.seq (.cnot 5 36) (.cnot 57 53))))
private def asconLinear320MinDepth_s3_b21 : LProg := (.seq (.seq (.seq (.cnot 50 38) (.cnot 61 54)) (.seq (.cnot 1 10) (.cnot 56 22))) (.seq (.seq (.cnot 25 35) (.cnot 16 28)) (.seq (.cnot 43 40) (.cnot 13 30))))
private def asconLinear320MinDepth_s3_b22 : LProg := (.seq (.seq (.seq (.cnot 8 42) (.cnot 18 52)) (.seq (.cnot 37 51) (.cnot 58 34))) (.seq (.seq (.cnot 11 38) (.cnot 20 61)) (.seq (.cnot 2 28) (.cnot 17 50))))
private def asconLinear320MinDepth_s3_b23 : LProg := (.seq (.seq (.seq (.cnot 15 35) (.cnot 56 40)) (.seq (.cnot 8 10) (.cnot 60 13))) (.seq (.seq (.cnot 39 1) (.cnot 57 54)) (.seq (.cnot 58 24) (.cnot 44 51))))
private def asconLinear320MinDepth_s3_b24 : LProg := (.seq (.seq (.seq (.cnot 55 42) (.cnot 33 16)) (.seq (.cnot 38 48) (.cnot 21 11))) (.seq (.seq (.cnot 7 50) (.cnot 32 35)) (.seq (.cnot 43 28) (.cnot 12 56))))
private def asconLinear320MinDepth_s3_b25 : LProg := (.seq (.seq (.seq (.cnot 37 20) (.cnot 15 10)) (.seq (.cnot 52 8) (.cnot 55 39))) (.seq (.seq (.cnot 13 6) (.cnot 26 40)) (.seq (.cnot 47 54) (.cnot 27 51))))
private def asconLinear320MinDepth_s3_b26 : LProg := (.seq (.seq (.seq (.cnot 19 2) (.cnot 4 38)) (.seq (.cnot 31 11) (.cnot 9 28))) (.seq (.seq (.cnot 30 43) (.cnot 35 22)) (.seq (.cnot 50 61) (.cnot 5 15))))
private def asconLinear320MinDepth_s3_b27 : LProg := (.seq (.seq (.seq (.cnot 29 2) (.cnot 63 12)) (.seq (.cnot 25 8) (.cnot 47 37))) (.seq (.seq (.cnot 28 40) (.cnot 11 14)) (.seq (.cnot 38 34) (.cnot 26 43))))
private def asconLinear320MinDepth_s3_b28 : LProg := (.seq (.seq (.cnot 27 50) (.seq (.cnot 63 9) (.cnot 33 30))) (.seq (.seq (.cnot 49 35) (.cnot 21 38)) (.seq (.cnot 19 28) (.cnot 41 11))))
def asconLinear320MinDepth_s3 : LinearCirc64 :=
  { prog := (.seq (.seq (.seq (.seq asconLinear320MinDepth_s3_b0 (.seq asconLinear320MinDepth_s3_b1 asconLinear320MinDepth_s3_b2)) (.seq (.seq asconLinear320MinDepth_s3_b3 asconLinear320MinDepth_s3_b4) (.seq asconLinear320MinDepth_s3_b5 asconLinear320MinDepth_s3_b6))) (.seq (.seq asconLinear320MinDepth_s3_b7 (.seq asconLinear320MinDepth_s3_b8 asconLinear320MinDepth_s3_b9)) (.seq (.seq asconLinear320MinDepth_s3_b10 asconLinear320MinDepth_s3_b11) (.seq asconLinear320MinDepth_s3_b12 asconLinear320MinDepth_s3_b13)))) (.seq (.seq (.seq asconLinear320MinDepth_s3_b14 (.seq asconLinear320MinDepth_s3_b15 asconLinear320MinDepth_s3_b16)) (.seq (.seq asconLinear320MinDepth_s3_b17 asconLinear320MinDepth_s3_b18) (.seq asconLinear320MinDepth_s3_b19 asconLinear320MinDepth_s3_b20))) (.seq (.seq (.seq asconLinear320MinDepth_s3_b21 asconLinear320MinDepth_s3_b22) (.seq asconLinear320MinDepth_s3_b23 asconLinear320MinDepth_s3_b24)) (.seq (.seq asconLinear320MinDepth_s3_b25 asconLinear320MinDepth_s3_b26) (.seq asconLinear320MinDepth_s3_b27 asconLinear320MinDepth_s3_b28)))))
    perm := [61, 18, 19, 3, 38, 15, 43, 17, 8, 28, 27, 21, 29, 23, 14, 32, 33, 50, 52, 2, 20, 31, 22, 30, 41, 25, 26, 51, 1, 46, 47, 11, 35, 16, 44, 45, 56, 37, 55, 49, 57, 24, 62, 60, 48, 39, 12, 54, 58, 59, 6, 4, 5, 63, 0, 42, 40, 53, 34, 36, 13, 7, 10, 9] }

private def asconLinear320MinDepth_s4_b0 : LProg := (.seq (.seq (.seq (.cnot 29 59) (.cnot 35 5)) (.seq (.cnot 33 63) (.cnot 41 7))) (.seq (.seq (.cnot 51 21) (.cnot 43 13)) (.seq (.cnot 57 23) (.cnot 61 27))))
private def asconLinear320MinDepth_s4_b1 : LProg := (.seq (.seq (.seq (.cnot 49 15) (.cnot 47 17)) (.seq (.cnot 37 3) (.cnot 62 55))) (.seq (.seq (.cnot 32 25) (.cnot 39 9)) (.seq (.cnot 53 19) (.cnot 31 1))))
private def asconLinear320MinDepth_s4_b2 : LProg := (.seq (.seq (.seq (.cnot 45 11) (.cnot 36 29)) (.seq (.cnot 12 35) (.cnot 40 33))) (.seq (.seq (.cnot 28 51) (.cnot 48 41)) (.seq (.cnot 25 62) (.cnot 20 43))))
private def asconLinear320MinDepth_s4_b3 : LProg := (.seq (.seq (.seq (.cnot 0 57) (.cnot 4 61)) (.seq (.cnot 56 49) (.cnot 24 47))) (.seq (.seq (.cnot 44 37) (.cnot 52 45)) (.seq (.cnot 16 39) (.cnot 60 53))))
private def asconLinear320MinDepth_s4_b4 : LProg := (.seq (.seq (.seq (.cnot 32 9) (.cnot 8 31)) (.seq (.cnot 29 6) (.cnot 35 42))) (.seq (.seq (.cnot 28 5) (.cnot 33 10)) (.seq (.cnot 41 18) (.cnot 25 2))))
private def asconLinear320MinDepth_s4_b5 : LProg := (.seq (.seq (.seq (.cnot 56 63) (.cnot 37 14)) (.seq (.cnot 43 50) (.cnot 57 34))) (.seq (.seq (.cnot 61 31) (.cnot 47 54)) (.seq (.cnot 16 23) (.cnot 36 13))))
private def asconLinear320MinDepth_s4_b6 : LProg := (.seq (.seq (.seq (.cnot 12 19) (.cnot 51 58)) (.seq (.cnot 48 62) (.cnot 45 22))) (.seq (.seq (.cnot 52 59) (.cnot 39 46)) (.seq (.cnot 53 30) (.cnot 32 55))))
private def asconLinear320MinDepth_s4_b7 : LProg := (.seq (.seq (.seq (.cnot 20 27) (.cnot 60 3)) (.seq (.cnot 4 11) (.cnot 8 15))) (.seq (.seq (.cnot 49 26) (.cnot 40 17)) (.seq (.cnot 24 1) (.cnot 44 21))))
private def asconLinear320MinDepth_s4_b8 : LProg := (.seq (.seq (.seq (.cnot 0 7) (.cnot 33 29)) (.seq (.cnot 60 35) (.cnot 16 25))) (.seq (.seq (.cnot 61 38) (.cnot 32 41)) (.seq (.cnot 51 47) (.cnot 0 43))))
private def asconLinear320MinDepth_s4_b9 : LProg := (.seq (.seq (.seq (.cnot 52 57) (.cnot 8 12)) (.seq (.cnot 49 45) (.cnot 24 28))) (.seq (.seq (.cnot 33 28) (.cnot 35 56)) (.seq (.cnot 41 36) (.cnot 52 61))))
private def asconLinear320MinDepth_s4_b10 : LProg := (.seq (.seq (.seq (.cnot 51 12) (.cnot 43 32)) (.seq (.cnot 57 48) (.cnot 8 45))) (.seq (.seq (.cnot 60 39) (.cnot 25 20)) (.seq (.cnot 24 16) (.cnot 40 47))))
private def asconLinear320MinDepth_s4_b11 : LProg := (.seq (.seq (.seq (.cnot 35 29) (.cnot 24 33)) (.seq (.cnot 52 16) (.cnot 57 53))) (.seq (.seq (.cnot 8 51) (.cnot 43 4)) (.seq (.cnot 32 60) (.cnot 0 39))))
private def asconLinear320MinDepth_s4_b12 : LProg := (.seq (.seq (.seq (.cnot 41 35) (.cnot 33 37)) (.seq (.cnot 51 61) (.cnot 40 32))) (.seq (.seq (.cnot 24 43) (.cnot 53 49)) (.seq (.cnot 8 33) (.cnot 37 52))))
private def asconLinear320MinDepth_s4_b13 : LProg := (.seq (.seq (.seq (.cnot 51 57) (.cnot 49 40)) (.seq (.cnot 53 44) (.cnot 8 41))) (.seq (.seq (.cnot 51 37) (.cnot 57 25)) (.seq (.cnot 51 8) (.cnot 49 57))))
private def asconLinear320MinDepth_s4_b14 : LProg := (.seq (.seq (.seq (.cnot 41 0) (.cnot 24 51)) (.seq (.cnot 49 51) (.cnot 53 24))) (.seq (.seq (.cnot 41 49) (.cnot 40 51)) (.seq (.cnot 45 53) (.cnot 16 24))))
private def asconLinear320MinDepth_s4_b15 : LProg := (.seq (.seq (.seq (.cnot 41 53) (.cnot 33 49)) (.seq (.cnot 15 45) (.cnot 59 16))) (.seq (.seq (.cnot 8 41) (.cnot 0 33)) (.seq (.cnot 35 49) (.cnot 40 53))))
private def asconLinear320MinDepth_s4_b16 : LProg := (.seq (.seq (.seq (.cnot 37 8) (.cnot 61 41)) (.seq (.cnot 25 49) (.cnot 32 53))) (.seq (.seq (.cnot 44 40) (.cnot 4 0)) (.seq (.cnot 51 37) (.cnot 25 61))))
private def asconLinear320MinDepth_s4_b17 : LProg := (.seq (.seq (.seq (.cnot 35 41) (.cnot 57 49)) (.seq (.cnot 52 8) (.cnot 13 0))) (.seq (.seq (.cnot 26 40) (.cnot 32 37)) (.seq (.cnot 43 51) (.cnot 62 25))))
private def asconLinear320MinDepth_s4_b18 : LProg := (.seq (.seq (.seq (.cnot 29 49) (.cnot 33 35)) (.seq (.cnot 41 52) (.cnot 44 8))) (.seq (.seq (.cnot 27 61) (.cnot 19 57)) (.seq (.cnot 36 0) (.cnot 37 43))))
private def asconLinear320MinDepth_s4_b19 : LProg := (.seq (.seq (.seq (.cnot 48 25) (.cnot 4 51)) (.seq (.cnot 24 8) (.cnot 53 32))) (.seq (.seq (.cnot 49 16) (.cnot 5 35)) (.seq (.cnot 56 41) (.cnot 1 52))))
private def asconLinear320MinDepth_s4_b20 : LProg := (.seq (.seq (.seq (.cnot 20 61) (.cnot 7 33)) (.seq (.cnot 63 29) (.cnot 12 57))) (.seq (.seq (.cnot 55 62) (.cnot 30 44)) (.seq (.cnot 60 37) (.cnot 25 8))))
private def asconLinear320MinDepth_s4_b21 : LProg := (.seq (.seq (.seq (.cnot 47 51) (.cnot 43 33)) (.seq (.cnot 48 44) (.cnot 20 49))) (.seq (.seq (.cnot 11 53) (.cnot 23 24)) (.seq (.cnot 36 32) (.cnot 31 52))))
private def asconLinear320MinDepth_s4_b22 : LProg := (.seq (.seq (.seq (.cnot 28 35) (.cnot 56 29)) (.seq (.cnot 45 41) (.cnot 37 52))) (.seq (.seq (.cnot 9 60) (.cnot 4 53)) (.seq (.cnot 39 35) (.cnot 12 25))))
private def asconLinear320MinDepth_s4_b23 : LProg := (.seq (.seq (.seq (.cnot 51 0) (.cnot 28 43)) (.seq (.cnot 17 47) (.cnot 21 8))) (.seq (.seq (.cnot 33 44) (.cnot 16 36)) (.seq (.cnot 57 56) (.cnot 29 32))))
private def asconLinear320MinDepth_s4_b24 : LProg := (.seq (.seq (.seq (.cnot 6 49) (.cnot 34 48)) (.seq (.cnot 2 20) (.cnot 38 41))) (.seq (.seq (.cnot 22 45) (.cnot 3 37)) (.seq (.cnot 39 60) (.cnot 47 28))))
private def asconLinear320MinDepth_s4_b25 : LProg := (.seq (.seq (.seq (.cnot 53 48) (.cnot 31 51)) (.seq (.cnot 0 49) (.cnot 52 12))) (.seq (.seq (.cnot 35 25) (.cnot 61 4)) (.seq (.cnot 14 43) (.cnot 6 29))))
private def asconLinear320MinDepth_s4_b26 : LProg := (.seq (.seq (.seq (.cnot 42 56) (.cnot 18 36)) (.seq (.cnot 26 57) (.cnot 2 16))) (.seq (.seq (.cnot 22 32) (.cnot 60 20)) (.seq (.cnot 24 39) (.cnot 37 40))))
private def asconLinear320MinDepth_s4_b27 : LProg := (.seq (.seq (.seq (.cnot 34 61) (.cnot 54 51)) (.seq (.cnot 58 12) (.cnot 42 52))) (.seq (.seq (.cnot 46 35) (.cnot 18 53)) (.seq (.cnot 50 4) (.cnot 38 31))))
private def asconLinear320MinDepth_s4_b28 : LProg := (.seq (.seq (.seq (.cnot 14 33) (.cnot 10 28)) (.seq (.cnot 8 43) (.cnot 10 37))) (.seq (.seq (.cnot 50 60) (.cnot 55 43)) (.seq (.cnot 54 0) (.cnot 58 47))))
private def asconLinear320MinDepth_s4_b29 : LProg := (.seq (.cnot 30 24) (.cnot 46 39))
def asconLinear320MinDepth_s4 : LinearCirc64 :=
  { prog := (.seq (.seq (.seq (.seq asconLinear320MinDepth_s4_b0 (.seq asconLinear320MinDepth_s4_b1 asconLinear320MinDepth_s4_b2)) (.seq (.seq asconLinear320MinDepth_s4_b3 asconLinear320MinDepth_s4_b4) (.seq asconLinear320MinDepth_s4_b5 asconLinear320MinDepth_s4_b6))) (.seq (.seq (.seq asconLinear320MinDepth_s4_b7 asconLinear320MinDepth_s4_b8) (.seq asconLinear320MinDepth_s4_b9 asconLinear320MinDepth_s4_b10)) (.seq (.seq asconLinear320MinDepth_s4_b11 asconLinear320MinDepth_s4_b12) (.seq asconLinear320MinDepth_s4_b13 asconLinear320MinDepth_s4_b14)))) (.seq (.seq (.seq asconLinear320MinDepth_s4_b15 (.seq asconLinear320MinDepth_s4_b16 asconLinear320MinDepth_s4_b17)) (.seq (.seq asconLinear320MinDepth_s4_b18 asconLinear320MinDepth_s4_b19) (.seq asconLinear320MinDepth_s4_b20 asconLinear320MinDepth_s4_b21))) (.seq (.seq (.seq asconLinear320MinDepth_s4_b22 asconLinear320MinDepth_s4_b23) (.seq asconLinear320MinDepth_s4_b24 asconLinear320MinDepth_s4_b25)) (.seq (.seq asconLinear320MinDepth_s4_b26 asconLinear320MinDepth_s4_b27) (.seq asconLinear320MinDepth_s4_b28 asconLinear320MinDepth_s4_b29)))))
    perm := [7, 52, 20, 37, 11, 35, 49, 33, 15, 60, 28, 53, 19, 0, 43, 45, 23, 47, 36, 57, 27, 8, 32, 24, 1, 2, 40, 61, 5, 6, 44, 31, 9, 10, 48, 42, 13, 14, 41, 46, 17, 18, 56, 50, 21, 22, 39, 54, 62, 26, 4, 58, 59, 30, 51, 55, 63, 34, 12, 16, 3, 38, 25, 29] }

def asconLinear320MinDepth : AsconLinear320 :=
  { s0 := asconLinear320MinDepth_s0, s1 := asconLinear320MinDepth_s1, s2 := asconLinear320MinDepth_s2, s3 := asconLinear320MinDepth_s3, s4 := asconLinear320MinDepth_s4 }

theorem asconLinear320MinDepth_correct :
    (∀ x : BitVec 64, permuteBits64 asconLinear320MinDepth.s0.perm (evalLinear64 asconLinear320MinDepth.s0.prog.toList x) = asconSigma0 x) ∧
    (∀ x : BitVec 64, permuteBits64 asconLinear320MinDepth.s1.perm (evalLinear64 asconLinear320MinDepth.s1.prog.toList x) = asconSigma1 x) ∧
    (∀ x : BitVec 64, permuteBits64 asconLinear320MinDepth.s2.perm (evalLinear64 asconLinear320MinDepth.s2.prog.toList x) = asconSigma2 x) ∧
    (∀ x : BitVec 64, permuteBits64 asconLinear320MinDepth.s3.perm (evalLinear64 asconLinear320MinDepth.s3.prog.toList x) = asconSigma3 x) ∧
    (∀ x : BitVec 64, permuteBits64 asconLinear320MinDepth.s4.perm (evalLinear64 asconLinear320MinDepth.s4.prog.toList x) = asconSigma4 x) :=
  ⟨checkLinear64Basis_sound asconLinear320MinDepth_s0 19 28 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide),
   checkLinear64Basis_sound asconLinear320MinDepth_s1 61 39 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide),
   checkLinear64Basis_sound asconLinear320MinDepth_s2 1 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide),
   checkLinear64Basis_sound asconLinear320MinDepth_s3 10 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide),
   checkLinear64Basis_sound asconLinear320MinDepth_s4 7 41 (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide)⟩

theorem asconLinear320MinDepth_metrics :
    asconLinear320MinDepth.wf = true ∧
    asconLinear320MinDepth.isStrictIdentity = false ∧
    asconLinear320MinDepth.totalCnot = 1163 ∧
    asconLinear320MinDepth.maxDepth = 24 ∧
    (asconLinear320MinDepth.s0.cnotCount = 234 ∧ asconLinear320MinDepth.s0.cnotDepth = 23) ∧
    (asconLinear320MinDepth.s1.cnotCount = 226 ∧ asconLinear320MinDepth.s1.cnotDepth = 24) ∧
    (asconLinear320MinDepth.s2.cnotCount = 238 ∧ asconLinear320MinDepth.s2.cnotDepth = 24) ∧
    (asconLinear320MinDepth.s3.cnotCount = 231 ∧ asconLinear320MinDepth.s3.cnotDepth = 24) ∧
    (asconLinear320MinDepth.s4.cnotCount = 234 ∧ asconLinear320MinDepth.s4.cnotDepth = 24) := by
  decide

end NistQuantum
