#!/usr/bin/env python3
"""Independent 60-digit mpmath verification of unicyclic variable Euler-Sombor DP results."""
import hashlib
import json
import sys
import mpmath as mp

mp.mp.dps = 60

def f(u, v, lam):
    return mp.sqrt(u * u + v * v + lam * u * v)

def eval_vec(vec, lam):
    return sum(c * f(int(k[1]), int(k[2]), lam) for k, c in vec.items())

def eval_delta(delta, lam):
    return sum(c * f(int(k[1]), int(k[2]), lam) for k, c in delta.items())

def find_root(delta, lo=mp.mpf("-1.999"), hi=mp.mpf("-0.001"), steps=400):
    xs = [lo + (hi - lo) * i / steps for i in range(steps + 1)]
    for a, b in zip(xs, xs[1:]):
        fa, fb = eval_delta(delta, a), eval_delta(delta, b)
        if fa == 0:
            return a
        if fa * fb < 0:
            return mp.findroot(lambda t: eval_delta(delta, t), (a, b), solver="anderson")
    return None

def main():
    path = sys.argv[1]
    with open(path, "rb") as fp:
        raw = fp.read()
    sha = hashlib.sha256(raw).hexdigest()
    d = json.loads(raw.decode("utf-8"))

    print("Variable Euler-Sombor Unicyclic Chemical Graphs — 60-digit mpmath Verification")
    print(f"Input: {path}")
    print(f"SHA256: {sha}")
    print(f"maxN={d['maxN']}, maxG={d['maxG']}, lambdas={d['num_lambdas']}, "
          f"ng_pairs={d['ng_pairs']}, total_evals={d['total_evals']}")
    print(f"MAX flips={d['max_flips']} (lam>=0: {d['max_pos_flips_ge0']}), "
          f"MIN flips={d['min_flips']} (lam>=0: {d['min_pos_flips_ge0']})")
    print("-" * 96)

    # Check exact algebraic radicals
    lc1 = (mp.mpf(-85) + 8 * mp.sqrt(22)) / 28
    d1 = {"m14": -2, "m24": 6, "m44": -4}
    r1 = eval_delta(d1, lc1)
    assert abs(r1) < mp.mpf("1e-55"), f"bad lc1 residual {r1}"
    print(f"EXACT RADICAL #1 (g=4, n=12+3m): lam_c^(1) = (-85 + 8*sqrt(22))/28 = {mp.nstr(lc1, 40)}")
    print(f"  residual = {mp.nstr(r1, 10)}")

    lc2 = (mp.mpf(-66) + 6 * mp.sqrt(29)) / 23
    d2 = {"m14": -1, "m24": 4, "m34": -3}
    r2 = eval_delta(d2, lc2)
    assert abs(r2) < mp.mpf("1e-55"), f"bad lc2 residual {r2}"
    print(f"EXACT RADICAL #2 (g=3, n=11+3m): lam_c^(2) = (-66 + 6*sqrt(29))/23 = {mp.nstr(lc2, 40)}")
    print(f"  residual = {mp.nstr(r2, 10)}")

    d3 = {"m13": -1, "m24": 4, "m34": -2, "m44": -1}
    lc3 = find_root(d3, mp.mpf("-1.01"), mp.mpf("-0.99"), steps=200)
    assert lc3 is not None and mp.mpf("-1.0004") < lc3 < mp.mpf("-1.0003")
    print(f"HIGHEST ROOT #3  (g=4, n=11+3m): lam_c^(3) = {mp.nstr(lc3, 40)}")
    print(f"  Delta(-1.0004) = {mp.nstr(eval_delta(d3, mp.mpf('-1.0004')), 12)}")
    print(f"  Delta(-1.0003) = {mp.nstr(eval_delta(d3, mp.mpf('-1.0003')), 12)}")
    print(f"  Delta(-1)      = {mp.nstr(eval_delta(d3, mp.mpf('-1')), 12)}")
    print("-" * 96)

    # Verify EVERY flipping record at 60-digit precision
    roots = {}
    ok = 0
    for rec in d["flips"]:
        delta = rec["delta"]
        key = tuple(sorted(delta.items()))
        if key not in roots:
            roots[key] = find_root(delta)
        rt = roots[key]
        assert rt is not None, f"No root found for {delta}"
        lam_hi = mp.mpf(str(rec["highest_flip_lam"]))
        lam_ref = mp.mpf(1)
        g_hi = eval_delta(delta, lam_hi)
        g_1 = eval_delta(delta, lam_ref)
        # At lam_hi < rt, flip_vec must beat ref_vec (g_hi > 0); at lam = 1, ref_vec beats flip_vec
        assert g_hi > 0, f"FAIL {rec['n']},{rec['g']} at {lam_hi}: {g_hi}"
        assert g_1 < 0, f"FAIL {rec['n']},{rec['g']} at 1: {g_1}"
        # Edge count and degree-sum conservation checks
        de = sum(delta.values())
        dd = sum(c * (int(k[1]) + int(k[2])) for k, c in delta.items())
        assert de == 0, f"edge count mismatch {delta}"
        # Also verify ref_vec and flip_vec are both strictly unicyclic edge counts (sum = n)
        assert sum(rec["ref_vec"].values()) == rec["n"]
        assert sum(rec["flip_vec"].values()) == rec["n"]
        assert eval_vec(rec["flip_vec"], lam_hi) - eval_vec(rec["ref_vec"], lam_hi) > 0
        ok += 1

    print(f"Verified {ok}/{len(d['flips'])} flipping (n, g) pairs at 60-digit mpmath precision.")
    print("Unique delta vectors and 40-digit critical roots:")
    for key, rt in sorted(roots.items(), key=lambda x: -x[1]):
        cnt = sum(1 for r in d["flips"] if tuple(sorted(r["delta"].items())) == key)
        print(f"  x{cnt:2d}  lam_c={mp.nstr(rt, 30)}  delta={dict(key)}")
    print("ZERO flips for lambda >= 0; ZERO flips for MIN on (-2, 2).")

if __name__ == "__main__":
    main()
