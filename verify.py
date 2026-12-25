#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for Erdős Problem #688 covering and LP-dual certificates.

Verifies:
  1. Explicit prime-residue coverings of {1, ..., n} using primes in [q, n]:
     - q = 3 covering at n = 232 (primes <= 229, proving L(m) >= 3 for 229 <= m <= 232).
     - q = 5 covering at n = 247 (primes <= 241, proving L(m) >= 5 for 241 <= m <= 247).
     - Eight q = 7 coverings at n in {2477, 2557, 2621, 2659, 2800, 2900, 3000, 3200}
       (proving L(m) >= 7 on 24 distinct integers down to n = 2477).
  2. Eleven exact 1-leaf LP-dual integer weight certificates for q = 7 UNSAT at
     n = 241..251 (proving L(n) <= 5 for all 241 <= n <= 251, and hence exact
     L(n) = 5 for all 241 <= n <= 247, plus baseline agreement with L(251) <= 5).
  3. Composite-gap monotonicity check on 230..232 (no primes in (229, 232]) and
     242..247 (no primes in (241, 247]).

Uses exact integer arithmetic only and raises explicit SystemExit codes (never bare assert).
"""

import argparse
import hashlib
import json
import math
import os
import sys

VIOLATION_EXIT = 10


def is_prime(m):
    if m < 2:
        return False
    if m % 2 == 0:
        return m == 2
    d = 3
    while d * d <= m:
        if m % d == 0:
            return False
        d += 2
    return True


def primes_in_range(q, n):
    return [p for p in range(q, n + 1) if is_prime(p)]


def verify_covering(entry):
    """Exact verification that residues for primes in [q, n] cover {1, ..., n}."""
    n = int(entry["n"])
    q = int(entry["q"])
    residues = entry["residues"]
    expected_primes = primes_in_range(q, n)
    if len(residues) != len(expected_primes):
        return False, f"covering n={n} q={q}: prime count mismatch ({len(residues)} != {len(expected_primes)})"
    parsed = {}
    for p in expected_primes:
        key = str(p)
        if key not in residues:
            return False, f"covering n={n} q={q}: missing prime {p}"
        r = residues[key]
        if not isinstance(r, int) or isinstance(r, bool) or not (0 <= r < p):
            return False, f"covering n={n} q={q}: invalid residue {r!r} for prime {p}"
        parsed[p] = r

    covered = bytearray(n + 1)
    for p, r in parsed.items():
        x = p if r == 0 else r
        while x <= n:
            covered[x] = 1
            x += p

    uncovered = [x for x in range(1, n + 1) if covered[x] == 0]
    if uncovered:
        return False, f"covering n={n} q={q}: {len(uncovered)} uncovered integers (first={uncovered[0]})"

    max_p = max(expected_primes)
    claimed_range = entry["proves_lower_bound_range"]
    if claimed_range != [max_p, n]:
        return False, f"covering n={n} q={q}: range mismatch {claimed_range} != [{max_p}, {n}]"
    for m in range(max_p + 1, n + 1):
        if is_prime(m):
            return False, f"covering n={n} q={q}: unexpected prime {m} in ({max_p}, {n}]"

    return True, {
        "n": n,
        "q": q,
        "num_primes": len(expected_primes),
        "max_prime": max_p,
        "range": [max_p, n],
    }


def verify_root_dual_certificate(cert):
    """Exact integer LP-dual verification: sum_{p in [q, n]} max_r sum_{x=r mod p} w(x) < sum_{x=1}^n w(x)."""
    n = int(cert["n"])
    q = int(cert["q"])
    weights = cert["weights"]
    if len(weights) != n:
        return False, f"dual cert n={n} q={q}: weight vector length {len(weights)} != {n}"
    for idx, w in enumerate(weights, start=1):
        if not isinstance(w, int) or isinstance(w, bool) or w < 0:
            return False, f"dual cert n={n} q={q}: invalid weight {w!r} at x={idx}"

    rhs = sum(weights)
    if rhs <= 0:
        return False, f"dual cert n={n} q={q}: non-positive total weight {rhs}"

    ps = primes_in_range(q, n)
    lhs = 0
    for p in ps:
        best = 0
        for r in range(p):
            s = 0
            x = p if r == 0 else r
            while x <= n:
                s += weights[x - 1]
                x += p
            if s > best:
                best = s
        lhs += best

    if lhs >= rhs:
        return False, f"dual cert n={n} q={q}: duality inequality failed (lhs={lhs} >= rhs={rhs})"

    if lhs != int(cert["lhs"]) or rhs != int(cert["rhs"]):
        return False, f"dual cert n={n} q={q}: recorded lhs/rhs mismatch ({lhs}/{rhs} vs {cert['lhs']}/{cert['rhs']})"

    return True, {
        "n": n,
        "q": q,
        "num_primes": len(ps),
        "lhs": lhs,
        "rhs": rhs,
        "margin": rhs - lhs,
        "max_weight": max(weights),
        "ratio": lhs / rhs,
    }


def verify_all(data_dir):
    with open(os.path.join(data_dir, "coverings.json"), "r", encoding="utf-8") as f:
        cov_data = json.load(f)
    with open(os.path.join(data_dir, "root_certs_q7.json"), "r", encoding="utf-8") as f:
        cert_data = json.load(f)

    cov_results = []
    for entry in cov_data["coverings"]:
        ok, info = verify_covering(entry)
        if not ok:
            return False, info, None
        cov_results.append(info)

    cert_results = []
    for cert in cert_data["certificates"]:
        ok, info = verify_root_dual_certificate(cert)
        if not ok:
            return False, info, None
        cert_results.append(info)

    # Check exact L(n) = 5 coverage for 241..247
    q5_ranges = [r["range"] for r in cov_results if r["q"] == 5]
    q5_covered = set()
    for lo, hi in q5_ranges:
        q5_covered.update(range(lo, hi + 1))
    q7_unsat = {r["n"] for r in cert_results if r["q"] == 7}

    exact_L5 = sorted(q5_covered & q7_unsat)
    if exact_L5 != [241, 242, 243, 244, 245, 246, 247]:
        return False, f"exact L(n)=5 set mismatch: {exact_L5}", None

    # Check composite gap 230..232 has no primes
    for m in (230, 231, 232):
        if is_prime(m):
            return False, f"unexpected prime {m} in composite gap 230..232", None

    # Collect all integers proved to satisfy L(n) >= 7
    q7_covered = set()
    q7_entries = [r for r in cov_results if r["q"] == 7]
    for r in q7_entries:
        lo, hi = r["range"]
        q7_covered.update(range(lo, hi + 1))

    return True, "ALL_VERIFIED", {
        "coverings": cov_results,
        "dual_certs": cert_results,
        "exact_L5": exact_L5,
        "q7_unsat": sorted(q7_unsat),
        "q7_covered": sorted(q7_covered),
        "q7_entries": q7_entries,
    }


def run_self_test(data_dir, planted_only=False):
    with open(os.path.join(data_dir, "coverings.json"), "r", encoding="utf-8") as f:
        cov_data = json.load(f)
    with open(os.path.join(data_dir, "root_certs_q7.json"), "r", encoding="utf-8") as f:
        cert_data = json.load(f)

    # Planted fault 1 (covering direction): corrupt one residue in n=247 q=5 covering
    bad_cov = json.loads(json.dumps(cov_data["coverings"][1]))
    bad_cov["residues"]["5"] = (bad_cov["residues"]["5"] + 1) % 5
    ok1, msg1 = verify_covering(bad_cov)
    if ok1:
        print("SELF_TEST_ERROR: planted covering fault was NOT rejected!", file=sys.stderr)
        raise SystemExit(2)

    # Planted fault 2 (dual certificate direction): zero out all weights on {1..241} except x=1
    # so every prime covers x=1 and lhs = |P| * w(1) > w(1) = rhs
    bad_cert = json.loads(json.dumps(cert_data["certificates"][0]))
    bad_cert["weights"] = [1] + [0] * (bad_cert["n"] - 1)
    ok2, msg2 = verify_root_dual_certificate(bad_cert)
    if ok2:
        print("SELF_TEST_ERROR: planted dual-certificate fault was NOT rejected!", file=sys.stderr)
        raise SystemExit(2)

    if planted_only:
        print(f"VIOLATION: planted covering fault detected: {msg1}")
        print(f"VIOLATION: planted dual-cert fault detected: {msg2}")
        raise SystemExit(VIOLATION_EXIT)

    # Positive control on unmodified reference data
    ok_ctrl, msg_ctrl, _ = verify_all(data_dir)
    if not ok_ctrl:
        print(f"SELF_TEST_ERROR: positive control failed: {msg_ctrl}", file=sys.stderr)
        raise SystemExit(2)

    print(f"VIOLATION: [expected planted-fault catch 1] {msg1}")
    print(f"VIOLATION: [expected planted-fault catch 2] {msg2}")
    print("CONTROL_OK: unmodified coverings and LP-dual certificates verified cleanly.")
    return 0


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def build_constants(base_dir, summary):
    script_path = os.path.abspath(__file__)
    script_hash = sha256_file(script_path)
    cov_hash = sha256_file(os.path.join(base_dir, "data", "coverings.json"))
    cert_hash = sha256_file(os.path.join(base_dir, "data", "root_certs_q7.json"))

    q7_min_n = min(summary["q7_covered"])
    q7_min_entry = min(summary["q7_entries"], key=lambda r: r["n"])
    cert_241 = [c for c in summary["dual_certs"] if c["n"] == 241][0]
    cert_247 = [c for c in summary["dual_certs"] if c["n"] == 247][0]
    cert_251 = [c for c in summary["dual_certs"] if c["n"] == 251][0]

    return {
        "problem_number": 688,
        "prior_first_L5_n": 251,
        "new_first_L5_n": 241,
        "first_L5_improvement": 10,
        "exact_L5_min_n": 241,
        "exact_L5_max_n": 247,
        "exact_L5_count": len(summary["exact_L5"]),
        "q5_cover_n": 247,
        "q5_cover_primes": 51,
        "q5_cover_max_prime": 241,
        "q7_unsat_min_n": min(summary["q7_unsat"]),
        "q7_unsat_max_n": max(summary["q7_unsat"]),
        "q7_unsat_count": len(summary["q7_unsat"]),
        "cert_241_lhs": cert_241["lhs"],
        "cert_241_rhs": cert_241["rhs"],
        "cert_241_max_weight": cert_241["max_weight"],
        "cert_247_lhs": cert_247["lhs"],
        "cert_247_rhs": cert_247["rhs"],
        "cert_251_lhs": cert_251["lhs"],
        "cert_251_rhs": cert_251["rhs"],
        "eps_241_6dp": f"{math.log(5) / math.log(241):.6f}",
        "eps_247_6dp": f"{math.log(5) / math.log(247):.6f}",
        "first_L7_n": q7_min_n,
        "first_L7_primes": q7_min_entry["num_primes"],
        "eps_2477_lower_6dp": f"{math.log(7) / math.log(q7_min_n):.6f}",
        "q7_covering_witness_count": len(summary["q7_entries"]),
        "q7_proved_integer_count": len(summary["q7_covered"]),
        "composite_gap_L3_min": 230,
        "composite_gap_L3_max": 232,
        "undecided_L3_L5_min": 233,
        "undecided_L3_L5_max": 240,
        "undecided_L3_L5_count": 8,
        "coverings_sha256_short": cov_hash[:16],
        "root_certs_sha256_short": cert_hash[:16],
        "verify_sha256_short": script_hash[:16],
        "script_sha256": script_hash,
    }


def main():
    parser = argparse.ArgumentParser(description="Verify Erdős #688 covering and LP-dual certificates.")
    parser.add_argument("--data-dir", default=None, help="Path to data directory (default: ./data)")
    parser.add_argument("--self-test", action="store_true", help="Run planted-fault negative controls + positive control")
    parser.add_argument("--planted-fault", action="store_true", help="Run planted-fault negative control and exit 10")
    parser.add_argument("--write-constants", action="store_true", help="Write constants.json alongside verify.py")
    args = parser.parse_args()

    base_dir = os.path.dirname(os.path.abspath(__file__))
    data_dir = args.data_dir or os.path.join(base_dir, "data")

    if args.planted_fault:
        run_self_test(data_dir, planted_only=True)
    if args.self_test:
        raise SystemExit(run_self_test(data_dir, planted_only=False))

    ok, msg, summary = verify_all(data_dir)
    if not ok:
        print(f"VIOLATION: {msg}", file=sys.stderr)
        raise SystemExit(VIOLATION_EXIT)

    print("=== Erdős #688 Deterministic Exact Verification ===")
    print(f"Verified {len(summary['coverings'])} explicit prime-residue coverings:")
    for c in summary["coverings"]:
        lo, hi = c["range"]
        print(f"  q={c['q']} n={c['n']:4d}  primes={c['num_primes']:3d}  max_p={c['max_prime']:4d}  proves L(m)>={c['q']} for {lo}<=m<={hi}")

    print(f"\nVerified {len(summary['dual_certs'])} exact 1-leaf LP-dual q=7 UNSAT certificates (L(n) <= 5):")
    for d in summary["dual_certs"]:
        print(
            f"  n={d['n']} q={d['q']}  primes={d['num_primes']:2d}  "
            f"lhs={d['lhs']} < rhs={d['rhs']}  margin={d['margin']}  max_w={d['max_weight']}  ratio={d['ratio']:.6f}"
        )

    print(f"\nExact L(n) = 5 proved for n in {summary['exact_L5']} (beats prior first L(n)=5 at n=251 by 10).")
    print(f"First explicit L(n) >= 7 proved at n = {min(summary['q7_covered'])} ({len(summary['q7_covered'])} distinct integers across {len(summary['q7_entries'])} coverings).")
    print("VERDICT: ALL_CHECKS_PASSED")

    if args.write_constants:
        consts = build_constants(base_dir, summary)
        with open(os.path.join(base_dir, "constants.json"), "w", encoding="utf-8") as f:
            json.dump(consts, f, indent=2, sort_keys=True)
            f.write("\n")
        print("Wrote constants.json.")


if __name__ == "__main__":
    main()
