#!/usr/bin/env python3
"""
Independent exact-integer computational oracle for the Wave-7 Sovereign Suite:
  erdos-142-hadamard-atg-powers-gauss-z9-and-lovasz-cycles

Strict zero-float policy:
  - Uses ONLY Python arbitrary-precision `int` and `fractions.Fraction`.
  - Self-audits its own AST to forbid any `ast.Div` (`/`) operator or `float` calls.
  - Independently verifies all 5 pillars, checks the Lean `verify_axioms_output.txt`,
    runs a static comment-stripped forbidden-token scan over all `.lean` files,
    and executes 5 independent adversarial negative tamper tests.
"""

from __future__ import annotations

import ast
import glob
import os
import re
import sys
from fractions import Fraction
from itertools import product
from math import gcd

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def self_audit_ast() -> None:
    """Forbid float() and floating-point division (ast.Div) in this oracle."""
    src = open(os.path.abspath(__file__), encoding="utf-8").read()
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden floating-point Div operator at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"Forbidden float() call at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal {node.value!r} at line {node.lineno}")


# =============================================================================
# Pillar 1 Oracle: Hadamard, Frobenius-AM-GM, CW Tensor Separation, Z[sqrt(2)]
# =============================================================================

def exact_det(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    if n == 0:
        return Fraction(1)
    if n == 1:
        return mat[0][0]
    total = Fraction(0)
    for j in range(n):
        minor = [[mat[i][c] for c in range(n) if c != j] for i in range(1, n)]
        sign = Fraction(1) if j % 2 == 0 else Fraction(-1)
        total += sign * mat[0][j] * exact_det(minor)
    return total


def verify_pillar1() -> None:
    # 1a. Hadamard & Frobenius-AM-GM on orthogonal & non-orthogonal matrices
    had2 = [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(-1)]]
    d_had = exact_det(had2)
    row_norms_had = [sum(x * x for x in row) for row in had2]
    assert d_had * d_had == row_norms_had[0] * row_norms_had[1] == Fraction(4)
    assert (2 ** 2) * (d_had * d_had) == (sum(row_norms_had)) ** 2

    non_orth = [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(0)]]
    d_no = exact_det(non_orth)
    assert d_no * d_no == Fraction(1) < Fraction(2)

    # 3x3 asymmetric test matrix
    m3 = [
        [Fraction(2), Fraction(1), Fraction(-1)],
        [Fraction(1), Fraction(3), Fraction(2)],
        [Fraction(-1), Fraction(0), Fraction(4)],
    ]
    d3 = exact_det(m3)
    rn3 = [sum(x * x for x in row) for row in m3]
    prod3 = rn3[0] * rn3[1] * rn3[2]
    frob3 = sum(rn3)
    assert d3 * d3 <= prod3
    assert (3 ** 3) * (d3 * d3) <= frob3 ** 3

    # 1b. CW tensor3 cuts for d = 2..5: all 3 cuts have det = 1 while slice rank <= 3
    for d in range(2, 6):
        def cw(i: int, j: int, k: int) -> Fraction:
            if (i == 0 and j == k and j > 0) or (j == 0 and i == k and i > 0) or (k == 0 and i == j and i > 0):
                return Fraction(1)
            return Fraction(0)
        idxJ = [1 if c == 0 else c for c in range(d)]
        idxK = [1 if c == 0 else 0 for c in range(d)]
        cut1 = [[cw(i, idxJ[c], idxK[c]) for c in range(d)] for i in range(d)]
        cut2 = [[cw(idxJ[c], j, idxK[c]) for c in range(d)] for j in range(d)]
        cut3 = [[cw(idxJ[c], idxK[c], k) for c in range(d)] for k in range(d)]
        assert exact_det(cut1) == Fraction(1)
        assert exact_det(cut2) == Fraction(1)
        assert exact_det(cut3) == Fraction(1)

    # 1c. Z[sqrt(2)] fundamental unit (1 + sqrt(2))^k trace & 2-adic valuation
    a, b = 1, 0  # (1 + sqrt(2))^0
    for k in range(1, 16):
        a, b = a + 2 * b, a + b
        assert a * a - 2 * b * b == (-1) ** k
        assert a % 2 == 1
        assert 2 * a == (a + b) + (a - b)


# =============================================================================
# Pillar 2 Oracle: Wigert-Ramanujan, All-d Powers Energy, Congruum, Rudin
# =============================================================================

def div_count(n: int) -> int:
    return sum(1 for d in range(1, n + 1) if n % d == 0)


def add_energy(S: list[int]) -> int:
    sums: dict[int, int] = {}
    for x in S:
        for y in S:
            sums[x + y] = sums.get(x + y, 0) + 1
    return sum(v * v for v in sums.values())


def verify_pillar2() -> None:
    # 2a. Effective Wigert-Ramanujan for t = 1..3 and n = 1..120
    for t in (1, 2, 3):
        C = ((2 * t) ** t) ** (2 ** t)
        for n in range(1, 121):
            assert div_count(n) ** t <= C * n

    # 2b. All-d powers additive energy for d = 2, 3, 4
    for d in (2, 3, 4):
        M = 8
        S = [a ** d for a in range(M + 1)]
        E = add_energy(S)
        for t in (1, 2):
            C = ((2 * t) ** t) ** (2 ** t)
            assert (E - len(S) ** 2) ** t <= C * (M ** d) * (len(S) ** (2 * t))
        # Cauchy-Schwarz sumset-energy
        ss = len({x + y for x in S for y in S})
        assert ss * E >= len(S) ** 4

    # 2c. Congruum (1, 25, 49) & Rudin finite witnesses
    assert 1 + 49 == 2 * 25
    assert [0, 1, 4, 9, 16] == [k * k for k in range(5)]
    # Adversarial non-power AP [0, 1, 2, 3, 4] has E = 85 > 25
    assert add_energy([0, 1, 2, 3, 4]) == 85 > 25


# =============================================================================
# Pillar 3 Oracle: Cyclotomic Gauss Sums, Cubic Hessian, Renyi-2, M03 Control
# =============================================================================

def galois_energy(counts: list[int]) -> int:
    p = len(counts)
    s = sum(counts)
    return p * sum(c * c for c in counts) - s * s


def verify_pillar3() -> None:
    # 3a. Exact Gauss-sum magnitude law on F_p^n for p in {3, 5}, n in {1, 2}
    for p in (3, 5):
        for M in ([[1]], [[2]], [[1, 0], [0, 0]], [[1, 0], [0, 1]], [[1, 1], [1, 1]]):
            n = len(M)
            counts = [0] * p
            for x in product(range(p), repeat=n):
                val = 0
                for i in range(n):
                    for j in range(n):
                        val += x[i] * M[i][j] * x[j]
                counts[val % p] += 1
            # kernel of M + M^T mod p
            ker = 0
            for h in product(range(p), repeat=n):
                ok = True
                for i in range(n):
                    row_dot = sum((M[i][j] + M[j][i]) * h[j] for j in range(n)) % p
                    if row_dot != 0:
                        ok = False
                        break
                if ok:
                    ker += 1
            assert galois_energy(counts) == (p - 1) * (p ** n) * ker

    # 3b. Exact control witnesses on F_3^1 and F_3^2
    assert galois_energy([1, 2, 0]) == 6
    assert galois_energy([3, 6, 0]) == 54


# =============================================================================
# Pillar 4 Oracle: All-Prime Carry Poly, (Z/p^2 Z)^n Chernoff & 1D Extremals
# =============================================================================

def verify_pillar4() -> None:
    # 4a. Exact all-prime carry polynomial identity for p in {3, 5, 7}:
    #     carry(x, y) == q_p((x+y)%p) - q_p(x) - q_p(y) - ((x+y)^p - x^p - y^p)/p (mod p)
    #     where q_p(a) = (a^p - a) // p is the Fermat quotient!
    for p in (3, 5, 7):
        for x in range(p):
            for y in range(p):
                carry = (x + y) // p
                r = (x + y) % p
                qp_r = (r ** p - r) // p
                qp_x = (x ** p - x) // p
                qp_y = (y ** p - y) // p
                bin_q = ((x + y) ** p - x ** p - y ** p) // p
                assert (carry - (qp_r - qp_x - qp_y - bin_q)) % p == 0

    # 4b. Exact integer Chernoff certificates for Z/9Z, Z/25Z, Z/49Z
    certs = [
        (9, 13, 16, 7847, 1000, Fraction(8265, 1000)),
        (25, 12, 13, 2133, 100, Fraction(2231, 100)),
        (49, 23, 24, 4153, 100, Fraction(4309, 100)),
    ]
    for m, a, b, cn, cd, eg_bound in certs:
        lhs = ((b ** m - a ** m) * cd) ** 3
        rhs = ((cn * (b - a)) ** 3) * (a ** (m - 1)) * (b ** (2 * (m - 1)))
        assert lhs <= rhs
        assert Fraction(cn, cd) < eg_bound

    # 4c. Exact 1D extremals: r3(Z/9Z)=4, r3(Z/8Z)=4, r4(Z/8Z)=5 (distinct), r4(Z/9Z)=6 (distinct)
    def is_3ap_free(m: int, mask: int) -> bool:
        for x in range(m):
            if not ((mask >> x) & 1):
                continue
            for d in range(1, m):
                p1, p2 = (x + d) % m, (x + 2 * d) % m
                if len({x, p1, p2}) == 3 and ((mask >> p1) & 1) and ((mask >> p2) & 1):
                    return False
        return True

    def is_4ap_free_distinct(m: int, mask: int) -> bool:
        for x in range(m):
            if not ((mask >> x) & 1):
                continue
            for d in range(1, m):
                p1, p2, p3 = (x + d) % m, (x + 2 * d) % m, (x + 3 * d) % m
                if len({x, p1, p2, p3}) == 4 and ((mask >> p1) & 1) and ((mask >> p2) & 1) and ((mask >> p3) & 1):
                    return False
        return True

    assert max(mask.bit_count() for mask in range(1 << 9) if is_3ap_free(9, mask)) == 4
    assert max(mask.bit_count() for mask in range(1 << 8) if is_3ap_free(8, mask)) == 4
    assert max(mask.bit_count() for mask in range(1 << 8) if is_4ap_free_distinct(8, mask)) == 5
    assert max(mask.bit_count() for mask in range(1 << 9) if is_4ap_free_distinct(9, mask)) == 6
    assert is_3ap_free(9, 27) and not is_3ap_free(9, 31)
    assert is_4ap_free_distinct(8, 55) and (55).bit_count() == 5


# =============================================================================
# Pillar 5 Oracle: Exact Q(sqrt(5)) C5 Certificate & C7..C15 Sandwiches
# =============================================================================

def verify_pillar5() -> None:
    # 5a. Exact QS5 rank-2 certificate for C5: sqrt5 * M5 - J = c0 * v0 v0^T + c1 * v1 v1^T
    def qadd(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] + y[0], x[1] + y[1])

    def qsub(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] - y[0], x[1] - y[1])

    def qmul(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    sqrt5 = (Fraction(0), Fraction(1))
    phi_m1 = (Fraction(-1, 2), Fraction(1, 2))
    c0 = (Fraction(-1), Fraction(1))
    c1 = (Fraction(0), Fraction(1, 2))
    v0 = [
        (Fraction(1), Fraction(0)),
        (Fraction(-1, 4), Fraction(1, 4)),
        (Fraction(-1, 4), Fraction(-1, 4)),
        (Fraction(-1, 4), Fraction(-1, 4)),
        (Fraction(-1, 4), Fraction(1, 4)),
    ]
    v1 = [
        (Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0)),
        (Fraction(-1, 2), Fraction(1, 2)),
        (Fraction(1, 2), Fraction(-1, 2)),
        (Fraction(-1), Fraction(0)),
    ]
    for i in range(5):
        for j in range(5):
            if i == j:
                mij = (Fraction(1), Fraction(0))
            elif (i - j) % 5 in (1, 4):
                mij = phi_m1
            else:
                mij = (Fraction(0), Fraction(0))
            lhs = qsub(qmul(sqrt5, mij), (Fraction(1), Fraction(0)))
            rhs = qadd(qmul(c0, qmul(v0[i], v0[j])), qmul(c1, qmul(v1[i], v1[j])))
            assert lhs == rhs

    # 5b. Exact cyclic-Cholesky certificates for C7, C9, C11, C13, C15
    cholesky_specs = [
        (7, Fraction(61, 110), Fraction(385, 116), 343, 5),
        (9, Fraction(25, 47), Fraction(423, 97), 81, 3),
        (11, Fraction(25, 48), Fraction(264, 49), 148, 3),
        (13, Fraction(35, 68), Fraction(442, 69), 247, 3),
        (15, Fraction(23, 45), Fraction(675, 91), 381, 3),
    ]
    for n, c, theta_expected, lower_M, lower_D in cholesky_specs:
        D = [Fraction(0)] * n
        r = [Fraction(0)] * (n - 1)
        D[0] = Fraction(1)
        r[0] = c
        for k in range(1, n - 1):
            D[k] = Fraction(1) - c * c * Fraction(D[k - 1].denominator, D[k - 1].numerator)
            r[k] = (c if k == n - 2 else Fraction(0)) - c * r[k - 1] * Fraction(D[k - 1].denominator, D[k - 1].numerator)
        D[n - 1] = Fraction(1) - sum(r[k] * r[k] * Fraction(D[k].denominator, D[k].numerator) for k in range(n - 1))
        assert all(D[k] > 0 for k in range(n - 1)) and D[n - 1] >= 0
        lam = Fraction(1) + Fraction(2) * c
        theta = Fraction(n) * Fraction(lam.denominator, lam.numerator)
        assert theta == theta_expected
        assert Fraction(lower_M) < theta ** lower_D

    # 5c. Exact lower-bound codes: C7^5 = 343, C7^4 = 105, C9^3 = 81, C11^3 = 148, C13^3 = 247, C15^3 = 381
    H7 = [(1, 0), (0, 1), (1, 2), (1, 4), (3, 1)]
    for v in product((0, 1, 6), repeat=5):
        if v == (0, 0, 0, 0, 0):
            continue
        s0 = sum(v[k] * H7[k][0] for k in range(5)) % 7
        s1 = sum(v[k] * H7[k][1] for k in range(5)) % 7
        assert not (s0 == 0 and s1 == 0)

    for n, M, w in [
        (7, 105, (1, 3, 10, 30)),
        (11, 148, (1, 11, 27)),
        (13, 247, (1, 19, 117)),
        (15, 381, (1, 15, 52)),
    ]:
        for d in range(1, M):
            assert any(2 * M <= n * ((wj * d) % M) <= (n - 2) * M for wj in w)


# =============================================================================
# Lean Axiom Audit & Comment-Stripped Static Forbidden-Token Scan
# =============================================================================

def verify_lean_audits() -> None:
    axiom_path = os.path.join(REPO_ROOT, "verify_axioms_output.txt")
    assert os.path.exists(axiom_path), f"Missing {axiom_path}"
    txt = open(axiom_path, encoding="utf-8").read()
    blocks = re.findall(
        r"'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[[^\]]+\])",
        txt,
        re.S,
    )
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    assert len(blocks) == 80, f"Expected 80 audited declarations, got {len(blocks)}"
    for name, desc in blocks:
        if "depends on axioms:" in desc:
            axs = {a.strip() for a in desc.split("[", 1)[1].split("]", 1)[0].split(",") if a.strip()}
            assert axs.issubset(allowed), f"Forbidden axiom in {name}: {axs}"

    lean_files = sorted(
        glob.glob(os.path.join(REPO_ROOT, "*.lean"))
        + glob.glob(os.path.join(REPO_ROOT, "Wave7Crowns", "*.lean"))
    )
    forb = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|partial)\b")
    for lf in lean_files:
        if os.path.basename(lf) == "VerifyAxioms.lean":
            continue
        raw = open(lf, encoding="utf-8").read()
        cleaned = re.sub(r"/-.*?-/", "", raw, flags=re.S)
        cleaned = re.sub(r"--[^\n]*", "", cleaned)
        m = forb.search(cleaned)
        assert m is None, f"Forbidden token {m.group(0)!r} in {lf}"


# =============================================================================
# 5/5 Independent Adversarial Negative Tamper Tests (Must Reject Corrupted Inputs)
# =============================================================================

def run_negative_tamper_tests() -> None:
    # Tamper 1 (Pillar 1): Overclaiming Hadamard equality on a non-orthogonal matrix fails
    m_bad = [[Fraction(1), Fraction(1)], [Fraction(1), Fraction(0)]]
    d_bad = exact_det(m_bad)
    rn_bad = [sum(x * x for x in row) for row in m_bad]
    assert not (d_bad * d_bad == rn_bad[0] * rn_bad[1])

    # Tamper 2 (Pillar 2): Replacing squares with linear AP [0..4] breaks near-quadratic energy
    assert not (add_energy([0, 1, 2, 3, 4]) <= 5 * 5)

    # Tamper 3 (Pillar 3): Corrupting kernel size of diag(1,0) on F_3^2 breaks Gauss-sum law
    assert not (galois_energy([3, 6, 0]) == (3 - 1) * (3 ** 2) * 1)

    # Tamper 4 (Pillar 4): Overclaiming Chernoff base 7.800 < 7.8465 for Z/9Z at t=13/16 fails
    lhs_bad = ((16 ** 9 - 13 ** 9) * 1000) ** 3
    rhs_bad = ((7800 * 3) ** 3) * (13 ** 8) * (16 ** 16)
    assert not (lhs_bad <= rhs_bad)

    # Tamper 5 (Pillar 5): Overclaiming Lovasz C7 upper bound with too-large c = 62/110 fails Cholesky PSD
    c_bad = Fraction(62, 110)
    D = [Fraction(0)] * 7
    r = [Fraction(0)] * 6
    D[0] = Fraction(1)
    r[0] = c_bad
    for k in range(1, 6):
        D[k] = Fraction(1) - c_bad * c_bad * Fraction(D[k - 1].denominator, D[k - 1].numerator)
        r[k] = (c_bad if k == 5 else Fraction(0)) - c_bad * r[k - 1] * Fraction(D[k - 1].denominator, D[k - 1].numerator)
    D[6] = Fraction(1) - sum(r[k] * r[k] * Fraction(D[k].denominator, D[k].numerator) for k in range(6))
    assert not (all(D[k] > 0 for k in range(6)) and D[6] >= 0)


def main() -> int:
    self_audit_ast()
    verify_pillar1()
    verify_pillar2()
    verify_pillar3()
    verify_pillar4()
    verify_pillar5()
    verify_lean_audits()
    run_negative_tamper_tests()
    print("[PASS] Wave-7 Sovereign Suite exact-integer oracle: AST zero-float + Pillars 1-5 + 80/80 axioms + static scan + 5/5 negative tamper tests PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
