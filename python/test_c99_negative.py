#!/usr/bin/env python3
"""
Automated C99 OpenQASM 2.0 Negative Test Suite (8 tamper & syntax-rejection cases).

Runs c99/verify_nist_quantum --check-single-sbox on temporary mutated copies of real
qasm/*.qasm files in /tmp (never modifying repository files) and asserts that EVERY
tampered or malformed OpenQASM 2.0 file is rejected with a non-zero exit code.

Usage:
  gcc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_nist_quantum c99/verify_nist_quantum.c
  python3 python/test_c99_negative.py
"""

import pathlib
import subprocess
import sys
import tempfile

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = REPO_ROOT / "c99" / "verify_nist_quantum"
BASE_QASM = REPO_ROOT / "qasm" / "keccak_chi5_inv_gidney_c1_td2_8and.qasm"


def run_check(qasm_path: pathlib.Path) -> subprocess.CompletedProcess:
    return subprocess.run(
        [str(BIN), "--check-single-sbox", str(qasm_path)],
        capture_output=True,
        text=True,
        cwd=str(REPO_ROOT),
    )


def main() -> None:
    if not BIN.exists():
        print(f"ERROR: C99 binary not found at {BIN}. Compile it first.", file=sys.stderr)
        sys.exit(1)

    orig = BASE_QASM.read_text(encoding="utf-8")

    # Sanity check: unmodified copy MUST pass (exit code 0)
    with tempfile.TemporaryDirectory(prefix="nist_q_neg_") as tmp:
        tmp_dir = pathlib.Path(tmp)
        clean_path = tmp_dir / "keccak_chi5_inv_clean.qasm"
        clean_path.write_text(orig, encoding="utf-8")
        res_clean = run_check(clean_path)
        assert res_clean.returncode == 0, f"Unmodified baseline unexpectedly failed:\n{res_clean.stderr}"
        print("=== C99 Strict OpenQASM 2.0 Negative Test Suite (8/8 tamper & syntax cases) ===")
        print("  [PASS BASELINE] Unmodified keccak_chi5_inv_gidney_c1_td2_8and.qasm accepted (exit 0)")

        cases = [
            (
                "1_invalid_creg_index",
                "Invalid classical register index: measure q[10] -> m[1]; when creg m[1];",
                orig.replace("measure q[10] -> m[0];", "measure q[10] -> m[1];", 1),
            ),
            (
                "2_wrong_creg_name",
                "Wrong classical register name: measure q[10] -> c[0];",
                orig.replace("measure q[10] -> m[0];", "measure q[10] -> c[0];", 1),
            ),
            (
                "3_invalid_if_value",
                "Out-of-range classical comparison: if (m == 2) x q[10];",
                orig.replace("if (m == 1) x q[10];", "if (m == 2) x q[10];", 1),
            ),
            (
                "4_oob_qubit_index",
                "Out-of-bounds qubit index: x q[999];",
                orig.replace("x q[18];", "x q[999];", 1),
            ),
            (
                "5_stub_gidney_and_dg",
                "Injected forbidden stub: gate gidney_and_dg a,b,t { h t; }",
                orig.replace("qreg q[24];", "gate gidney_and_dg a,b,t { h t; }\nqreg q[24];", 1),
            ),
            (
                "6_corrupted_tdg_to_t",
                "Corrupted gate body: tdg a; -> t a; inside gate gidney_and_td1",
                orig.replace("tdg a;", "t a;", 1),
            ),
            (
                "7_flipped_cnot_control",
                "Flipped CNOT control wire: cx q[1],q[13]; -> cx q[0],q[13];",
                orig.replace("cx q[1],q[13];", "cx q[0],q[13];", 1),
            ),
            (
                "8_unknown_statement",
                "Unknown / malformed OpenQASM statement: bogus q[0];",
                orig + "\nbogus q[0];\n",
            ),
        ]

        for idx, (slug, desc, mutated) in enumerate(cases, start=1):
            assert mutated != orig, f"Mutation {slug} did not change the QASM text!"
            mpath = tmp_dir / f"keccak_chi5_inv_{slug}.qasm"
            mpath.write_text(mutated, encoding="utf-8")
            res = run_check(mpath)
            if res.returncode == 0:
                print(f"  [FAIL] Case {idx} ({slug}) was NOT rejected! {desc}", file=sys.stderr)
                sys.exit(1)
            err_line = (res.stderr.strip().splitlines() or ["(non-zero exit)"])[0]
            print(f"  [PASS REJECT {idx}/8] {slug:<24} -> exit={res.returncode} ({err_line})")

    print("\n[PASS] ALL 8/8 C99 NEGATIVE OPENQASM 2.0 TESTS REJECTED AS EXPECTED!")


if __name__ == "__main__":
    main()
