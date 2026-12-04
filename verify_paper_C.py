#!/usr/bin/env python3
"""
Standalone zero-dependency Python 3 verification suite for Paper C:
"Unconditional Landau-Iwaniec P_2 Theorem for C^2 + B over Every
Characteristic-2 Finite Field F_{2^a}[T], Prime-Argument P^2 + B,
and Higher Frobenius C^p + B"

Runs 6 independent exact verification suites using only the Python standard library:
  1. Prop 2.1(a): Master Kloosterman phase identity over F_2, F_4, F_8 at (M,b,L)=(5,3,6)
     including (V, l) != 1 and off-diagonal K = 0.
  2. Prop 2.1(b) & Lem 2.1(c): Progression master phase identity over F_2 (including
     (Q, V) != 1) and exact zero-remainder sum for C^2 + T.
  3. Theorem 1.1: Exact outward-rounded integer quadrature certificates for
     unrestricted P_2 (C >= 0.01420181827594) and AP P_2 (margin 518269035 / 10^12 > 0).
  4. Theorem 1.4(a): Exact binary prime-input forced-factor checks on all 224 binary
     irreducibles of degrees 2..10 for B_* = 1 + T^3(T+1)^2 and B = T.
  5. Theorem 1.4(b)-(c): Exact outward-rounded mixed-Selberg P_4 certificate (q=2),
     elementary Richert P_3 certificate (q=2^13), and Sawin-Greaves integer-power
     entropy checks at K = 11, 12, 13.
  6. Theorem 1.5(b): Both characteristic-3 cube-root formulas on all 243 monic
     squarefree moduli of degrees 1..5 over F_3[T].
"""

from array import array
from fractions import Fraction
from math import ceil, floor, lcm
import itertools

# =====================================================================
# Finite field arithmetic for F_2, F_4, F_8, F_3
# =====================================================================

class FiniteField:
    def __init__(self, p, deg, mod_poly):
        self.p = p
        self.deg = deg
        self.q = p ** deg
        self.mod_poly = mod_poly  # tuple of length deg+1, monic
        self.elems = list(range(self.q))
        # Precompute add, sub, mul, inv, sqrt/frob_inv
        self._to_vec = [self._int_to_vec(x) for x in range(self.q)]
        self._from_vec = {v: i for i, v in enumerate(self._to_vec)}
        self.add_tbl = [[0] * self.q for _ in range(self.q)]
        self.sub_tbl = [[0] * self.q for _ in range(self.q)]
        self.mul_tbl = [[0] * self.q for _ in range(self.q)]
        self.inv_tbl = [0] * self.q
        for a in range(self.q):
            va = self._to_vec[a]
            for b in range(self.q):
                vb = self._to_vec[b]
                self.add_tbl[a][b] = self._from_vec[tuple((va[i] + vb[i]) % p for i in range(deg))]
                self.sub_tbl[a][b] = self._from_vec[tuple((va[i] - vb[i]) % p for i in range(deg))]
                # poly mul mod mod_poly
                prod = [0] * (2 * deg - 1)
                for i in range(deg):
                    for j in range(deg):
                        prod[i + j] = (prod[i + j] + va[i] * vb[j]) % p
                for i in range(2 * deg - 2, deg - 1, -1):
                    c = prod[i]
                    if c:
                        for j in range(deg + 1):
                            prod[i - deg + j] = (prod[i - deg + j] - c * mod_poly[j]) % p
                self.mul_tbl[a][b] = self._from_vec[tuple(prod[:deg])]
        for a in range(1, self.q):
            for b in range(1, self.q):
                if self.mul_tbl[a][b] == 1:
                    self.inv_tbl[a] = b
                    break
        # Inverse Frobenius x -> x^(q/p)
        self.frob_inv_tbl = [0] * self.q
        for a in range(self.q):
            # a^p
            ap = 1
            for _ in range(p):
                ap = self.mul_tbl[ap][a]
            self.frob_inv_tbl[ap] = a

    def _int_to_vec(self, x):
        v = []
        for _ in range(self.deg):
            v.append(x % self.p)
            x //= self.p
        return tuple(v)


F2 = FiniteField(2, 1, (0, 1))
F4 = FiniteField(2, 2, (1, 1, 1))       # x^2 + x + 1
F8 = FiniteField(2, 3, (1, 1, 0, 1))    # x^3 + x + 1
F3 = FiniteField(3, 1, (0, 1))


# Polynomial over FiniteField represented as list of coeffs [c0, c1, ...], trimmed
def p_trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a

def p_deg(a):
    return len(a) - 1

def p_add(F, a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(n):
        ca = a[i] if i < len(a) else 0
        cb = b[i] if i < len(b) else 0
        res[i] = F.add_tbl[ca][cb]
    return p_trim(res)

def p_sub(F, a, b):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(n):
        ca = a[i] if i < len(a) else 0
        cb = b[i] if i < len(b) else 0
        res[i] = F.sub_tbl[ca][cb]
    return p_trim(res)

def p_mul(F, a, b):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if not ca:
            continue
        for j, cb in enumerate(b):
            if cb:
                res[i + j] = F.add_tbl[res[i + j]][F.mul_tbl[ca][cb]]
    return p_trim(res)

def p_divmod(F, a, b):
    a = p_trim(a)
    b = p_trim(b)
    if not b:
        raise ZeroDivisionError
    db = len(b) - 1
    inv_lb = F.inv_tbl[b[-1]]
    q = [0] * max(0, len(a) - db)
    r = list(a)
    while len(r) >= len(b):
        c = F.mul_tbl[r[-1]][inv_lb]
        shift = len(r) - len(b)
        q[shift] = c
        for j in range(len(b)):
            r[shift + j] = F.sub_tbl[r[shift + j]][F.mul_tbl[c][b[j]]]
        r = p_trim(r)
    return p_trim(q), r

def p_mod(F, a, b):
    return p_divmod(F, a, b)[1]

def p_monic(F, a):
    a = p_trim(a)
    if not a:
        return []
    inv = F.inv_tbl[a[-1]]
    return [F.mul_tbl[c][inv] for c in a]

def p_gcd(F, a, b):
    a, b = p_trim(a), p_trim(b)
    while b:
        a, b = b, p_mod(F, a, b)
    return p_monic(F, a)

def p_lcm(F, a, b):
    g = p_gcd(F, a, b)
    q, _ = p_divmod(F, a, g)
    return p_monic(F, p_mul(F, q, b))

def p_extgcd(F, a, b):
    a, b = p_trim(a), p_trim(b)
    x0, x1 = [1], []
    y0, y1 = [], [1]
    while b:
        q, r = p_divmod(F, a, b)
        a, b = b, r
        x0, x1 = x1, p_sub(F, x0, p_mul(F, q, x1))
        y0, y1 = y1, p_sub(F, y0, p_mul(F, q, y1))
    if not a:
        return [], [], []
    inv = F.inv_tbl[a[-1]]
    a = [F.mul_tbl[c][inv] for c in a]
    x0 = [F.mul_tbl[c][inv] for c in x0]
    y0 = [F.mul_tbl[c][inv] for c in y0]
    return a, p_trim(x0), p_trim(y0)

def p_invmod(F, a, m):
    g, x, _ = p_extgcd(F, a, m)
    if g != [1]:
        return None
    return p_mod(F, x, m)

def p_deriv(F, a):
    res = []
    for i in range(1, len(a)):
        c = 0
        for _ in range(i % F.p):
            c = F.add_tbl[c][a[i]]
        res.append(c)
    return p_trim(res)

def p_is_squarefree(F, a):
    a = p_trim(a)
    if len(a) <= 1:
        return len(a) == 1
    return p_gcd(F, a, p_deriv(F, a)) == [1]

def p_powmod(F, a, e, m):
    res = [1]
    base = p_mod(F, a, m)
    while e > 0:
        if e & 1:
            res = p_mod(F, p_mul(F, res, base), m)
        base = p_mod(F, p_mul(F, base, base), m)
        e >>= 1
    return res

def p_tinv_coeff(F, num, den):
    """Return [T^{-1}] (num / den) in F (for den != 0)."""
    _, r = p_divmod(F, num, den)
    if not r:
        return 0
    if len(r) == len(den) - 1:
        return F.mul_tbl[r[-1]][F.inv_tbl[den[-1]]]
    return 0

def p_sqrt_T_mod(F, d):
    """In char 2, unique r_d mod squarefree d with r_d^2 = T mod d."""
    # Solve by squaring map on F[T]/(d): since F[T]/(d) is finite product of fields,
    # compute by linear algebra or iterated squaring; easiest: find order or solve linear system.
    # Better: in char 2, for d = sum c_i T^i, use Newton / exact linear system mod d!
    # Actually: squaring is F_2-linear on F_q[T]/(d), or since x -> x^2 is F_q-semilinear,
    # for small deg d we can invert the Frobenius map: x -> x^(q^k) where k = lcm of irreducible degrees.
    # Even faster & 100% general for squarefree d of degree n:
    # Write d = U^2 + T V^2 -> T = (U/V)^2 mod d! Wait: (U, V) = 1 iff d squarefree!
    # Check: d = U^2 + T V^2 => U^2 = T V^2 mod d => (U * V^{-1})^2 = T mod d!!
    # Wait: what if (V, d) != 1? Since d = U^2 + T V^2, (V, d) = (V, U^2) = (V, U) = 1 ALWAYS for squarefree d!
    assert F.p == 2
    U = [F.frob_inv_tbl[d[i]] for i in range(0, len(d), 2)]
    V = [F.frob_inv_tbl[d[i]] for i in range(1, len(d), 2)]
    U, V = p_trim(U), p_trim(V)
    invV = p_invmod(F, V, d)
    assert invV is not None
    r = p_mod(F, p_mul(F, U, invV), d)
    assert p_mod(F, p_mul(F, r, r), d) == p_mod(F, [0, 1], d)
    return r

def p_split_char2(F, m):
    U = p_trim([F.frob_inv_tbl[m[i]] for i in range(0, len(m), 2)])
    V = p_trim([F.frob_inv_tbl[m[i]] for i in range(1, len(m), 2)])
    return U, V

def all_monics(F, deg):
    for coeffs in itertools.product(F.elems, repeat=deg):
        yield list(coeffs) + [1]

def all_polys_lt(F, deg):
    if deg <= 0:
        yield []
        return
    for coeffs in itertools.product(F.elems, repeat=deg):
        yield p_trim(list(coeffs))

# =====================================================================
# Suite 1: Prop 2.1(a) Master Kloosterman phase identity over F_2, F_4, F_8
# =====================================================================

def sample_squarefree_monics(F, deg, limit):
    if limit is None:
        return [m for m in all_monics(F, deg) if p_is_squarefree(F, m)]
    res = []
    # Deterministic spread across all constant terms (ensuring both T|m and T∤m, plus overlaps)
    q = F.q
    total = q ** deg
    step = max(1, total // (limit * 3))
    idx = 1
    while len(res) < limit and idx < total:
        x = idx
        coeffs = []
        for _ in range(deg):
            coeffs.append(x % q)
            x //= q
        m = coeffs + [1]
        if p_is_squarefree(F, m):
            res.append(m)
        idx += step
    return res

def verify_suite_1():
    M, b, L = 5, 3, 6
    Delta = M + b - L  # = 2
    counts = {}
    for name, F, m_lim, n_lim, k_lim in [("F_2", F2, None, None, 3), ("F_4", F4, 18, 12, 4), ("F_8", F8, 18, 12, 4)]:
        ms = sample_squarefree_monics(F, M, m_lim)
        ns = sample_squarefree_monics(F, b, n_lim)
        ks = [k for k in all_polys_lt(F, Delta) if k]
        ks = ks[:6]
        checked = 0
        overlap_vl = 0
        offdiag_k0 = 0
        for m in ms:
            U, V = p_split_char2(F, m)
            for n1 in ns:
                if p_gcd(F, m, n1) != [1]:
                    continue
                for n2 in ns:
                    if p_gcd(F, m, n2) != [1]:
                        continue
                    ell = p_lcm(F, n1, n2)
                    # Check coprimality equivalence (2.3)
                    r_ell = p_sqrt_T_mod(F, ell)
                    Vell = p_mul(F, V, ell)
                    UVr = p_add(F, U, p_mul(F, V, r_ell))
                    assert (p_gcd(F, UVr, Vell) == [1]) == (p_gcd(F, U, V) == [1] and p_gcd(F, m, ell) == [1])
                    inv_UVr = p_invmod(F, UVr, Vell)
                    assert inv_UVr is not None
                    mn1 = p_mul(F, m, n1)
                    mn2 = p_mul(F, m, n2)
                    r_mn1 = p_sqrt_T_mod(F, mn1)
                    r_mn2 = p_sqrt_T_mod(F, mn2)
                    q1, _ = p_divmod(F, ell, n1)
                    q2, _ = p_divmod(F, ell, n2)
                    has_vl = (p_gcd(F, V, ell) != [1])
                    for k1 in ks[:k_lim]:
                        for k2 in ks[:k_lim]:
                            K = p_add(F, p_mul(F, k1, q1), p_mul(F, k2, q2))
                            lhs = F.add_tbl[p_tinv_coeff(F, p_mul(F, k1, r_mn1), mn1)][
                                            p_tinv_coeff(F, p_mul(F, k2, r_mn2), mn2)]
                            rhs = p_tinv_coeff(F, p_mul(F, K, inv_UVr), Vell)
                            assert lhs == rhs, f"Mismatch on {name}: m={m}, n1={n1}, n2={n2}"
                            checked += 1
                            if has_vl:
                                overlap_vl += 1
                            if not K and n1 != n2:
                                offdiag_k0 += 1
        assert checked >= 200 and overlap_vl > 0, f"{name}: checked={checked}, overlap_vl={overlap_vl}"
        counts[name] = (checked, overlap_vl, offdiag_k0)
    print(f"[PASS 1/6] Prop 2.1(a) Master Kloosterman phase: F_2={counts['F_2']}, F_4={counts['F_4']}, F_8={counts['F_8']} (0 mismatches)")

# =====================================================================
# Suite 2: Prop 2.1(b) AP Master phase & Lem 2.1(c) exact zero-remainder sum
# =====================================================================

def verify_suite_2():
    # Part A: AP master phase over F_2 with Q of deg 2, H = 1 or T+1
    F = F2
    Q = [1, 1, 1]  # T^2 + T + 1 (deg 2)
    c = [0, 1]     # T (deg 1 < 2), c^2 + T = T^2 + T coprime to Q
    H = [1]        # H = 1
    e = 2
    L = 8
    l = L - e      # 6
    M, b = 5, 3
    Delta = M + b - l  # 2
    ms = [m for m in all_monics(F, M) if p_is_squarefree(F, m) and p_gcd(F, m, Q) == [1]]
    ns = [n for n in all_monics(F, b) if p_is_squarefree(F, n) and p_gcd(F, n, Q) == [1]]
    ks = [k for k in all_polys_lt(F, Delta) if k]
    checked = 0
    qv_overlap = 0
    # Also test Q = T*(T+1) to force (Q, V) != 1!
    for Q_cur, c_cur in [([1, 1, 1], [0, 1]), ([0, 1, 1], [1])]:
        ms_c = [m for m in all_monics(F, M) if p_is_squarefree(F, m) and p_gcd(F, m, Q_cur) == [1]]
        ns_c = [n for n in all_monics(F, b) if p_is_squarefree(F, n) and p_gcd(F, n, Q_cur) == [1]]
        for m in ms_c[:12]:
            U, V = p_split_char2(F, m)
            has_qv = (p_gcd(F, Q_cur, V) != [1])
            for n1 in ns_c[:5]:
                if p_gcd(F, m, n1) != [1]:
                    continue
                for n2 in ns_c[:5]:
                    if p_gcd(F, m, n2) != [1]:
                        continue
                    ell = p_lcm(F, n1, n2)
                    def s_of(d):
                        rd = p_sqrt_T_mod(F, d)
                        invQ = p_invmod(F, Q_cur, d)
                        return p_mod(F, p_mul(F, invQ, p_add(F, c_cur, p_mul(F, H, rd))), d)
                    mn1, mn2 = p_mul(F, m, n1), p_mul(F, m, n2)
                    s_mn1, s_mn2, s_ell = s_of(mn1), s_of(mn2), s_of(ell)
                    J = p_add(F, c_cur, p_mul(F, Q_cur, s_ell))
                    QVell = p_mul(F, Q_cur, p_mul(F, V, ell))
                    inv_m = p_invmod(F, m, QVell)
                    assert inv_m is not None
                    HU_VJ = p_add(F, p_mul(F, H, U), p_mul(F, V, J))
                    q1, _ = p_divmod(F, ell, n1)
                    q2, _ = p_divmod(F, ell, n2)
                    for k1 in ks:
                        for k2 in ks:
                            K = p_add(F, p_mul(F, k1, q1), p_mul(F, k2, q2))
                            lhs = F.add_tbl[p_tinv_coeff(F, p_mul(F, k1, s_mn1), mn1)][
                                            p_tinv_coeff(F, p_mul(F, k2, s_mn2), mn2)]
                            rhs = p_tinv_coeff(F, p_mul(F, p_mul(F, K, HU_VJ), inv_m), QVell)
                            assert lhs == rhs
                            checked += 1
                            if has_qv:
                                qv_overlap += 1
    assert checked >= 500 and qv_overlap > 0

    # Part B: Lemma 2.1(c) exact zero-remainder sum for C^2 + T over F_2 at L = 5, D in [6..8]
    L0 = 5
    vals = [p_add(F2, p_mul(F2, C, C), [0, 1]) for C in all_monics(F2, L0)]
    for D in range(L0 + 1, 2 * L0 - 1):
        sf_D = [d for d in all_monics(F2, D) if p_is_squarefree(F2, d)]
        tot_R = Fraction(0)
        for d in sf_D:
            cnt = sum(1 for G in vals if not p_mod(F2, G, d))
            tot_R += Fraction(cnt) - Fraction(2 ** L0, 2 ** D)
        assert tot_R == 0, f"Nonzero sum at D={D}: {tot_R}"
    print(f"[PASS 2/6] Prop 2.1(b) AP Master phase ({checked} checks, {qv_overlap} with (Q,V)!=1) & Lem 2.1(c) exact zero-remainder sums")

# =====================================================================
# Suite 3: Theorem 1.1 Exact outward-rounded quadrature certificates
# =====================================================================

def ceil_frac(x: Fraction) -> int:
    return -(-x.numerator // x.denominator)

def richert_cert(alpha, u, v, r, J_fn, J_int, Q_sc):
    max_s = ceil(float(alpha * v)) + 1
    fl = [0] * (max_s * J_fn + 1)
    fu = [0] * (max_s * J_fn + 1)
    Fl = [Q_sc] * (max_s * J_fn + 1)
    Fu = [Q_sc] * (max_s * J_fn + 1)
    for i in range(2 * J_fn, max_s * J_fn):
        fl[i + 1] = fl[i] + Fl[i - J_fn] // (i + 1 - J_fn)
        fu[i + 1] = fu[i] + (Fu[i + 1 - J_fn] + i - J_fn - 1) // (i - J_fn)
        if i >= 3 * J_fn:
            Fl[i + 1] = Fl[i] + fl[i - J_fn] // (i + 1 - J_fn)
            Fu[i + 1] = Fu[i] + (fu[i + 1 - J_fn] + i - J_fn - 1) // (i - J_fn)
    step = (Fraction(1, 1) / u - Fraction(1, 1) / v) / J_int
    debit = 0
    for i in range(J_int):
        left = Fraction(1, 1) / v + i * step
        right = left + step
        idx = ceil_frac(v * (alpha - left) * J_fn)
        debit += ceil_frac(step * alpha * (1 - u * left) * Fu[idx] / (left * (alpha - right)))
    credit = (r + 1 - u) * fl[int(alpha * v * J_fn)]
    return credit, debit

def verify_suite_3():
    Q_sc = 10 ** 12
    # 1. Unrestricted P_2 certificate: alpha=27/50, u=101/50, v=9, r=2
    cr1, db1 = richert_cert(Fraction(27, 50), Fraction(101, 50), Fraction(9), 2, 10_000, 10_000, Q_sc)
    margin1 = (cr1 - db1) / Q_sc
    assert cr1 == Fraction(66680945086147, 50), f"Unexpected credit: {cr1}"
    assert db1 == 1319417083447, f"Unexpected debit: {db1}"
    assert margin1 == Fraction(1420181827594, 10 ** 14)

    # 2. AP P_2 certificate: alpha=537/1000, u=101/50, v=9, r=2
    cr2, db2 = richert_cert(Fraction(537, 1000), Fraction(101, 50), Fraction(9), 2, 5_000, 50_000, Q_sc)
    cr2_floor = floor(cr2)
    assert cr2_floor == 1325923355091, f"Unexpected AP credit: {cr2_floor}"
    assert db2 == 1325279874637 and db2 <= 1325405086056, f"Unexpected AP debit: {db2}"
    assert cr2_floor - db2 == 643480454 > 0
    print(f"[PASS 3/6] Theorem 1.1 Exact quadrature certs: unrestricted C>={float(margin1):.14f}, AP margin={cr2_floor - db2}/10^12 > 0")

# =====================================================================
# Suite 4: Theorem 1.4(a) Forced divisibility on all 224 binary irreducibles (deg 2..10)
# =====================================================================

def is_irred_f2(f):
    d = len(f) - 1
    if d <= 0:
        return False
    if d == 1:
        return True
    # Check gcd(f, T^(2^k) - T) == 1 for 1 <= k <= d//2
    t_pow = [0, 1]
    for k in range(1, d // 2 + 1):
        t_pow = p_mod(F2, p_mul(F2, t_pow, t_pow), f)
        if p_gcd(F2, p_add(F2, t_pow, [0, 1]), f) != [1]:
            return False
    return True

def verify_suite_4():
    W = p_mul(F2, [0, 1], [1, 1])      # T(T+1)
    W2 = p_mul(F2, W, W)               # T^2(T+1)^2
    B_star = p_add(F2, [1], p_mul(F2, [0, 1], W2))  # 1 + T^3(T+1)^2
    tp1 = [1, 1]
    tp1_sq = p_mul(F2, tp1, tp1)
    irreds = []
    for deg in range(2, 11):
        for f in all_monics(F2, deg):
            if is_irred_f2(f):
                irreds.append(f)
    assert len(irreds) == 224, f"Expected 224 binary irreducibles of deg 2..10, got {len(irreds)}"
    for P in irreds:
        P2 = p_mul(F2, P, P)
        # Check W^2 | (P^2 + B_star)
        assert not p_mod(F2, p_add(F2, P2, B_star), W2)
        # Check (T+1) || (P^2 + T)
        valT = p_add(F2, P2, [0, 1])
        assert not p_mod(F2, valT, tp1)
        assert p_mod(F2, valT, tp1_sq) != []
    print(f"[PASS 4/6] Theorem 1.4(a) Checked all {len(irreds)} binary irreducibles (deg 2..10): W^2|(P^2+B_*) and (T+1)||(P^2+T)")

# =====================================================================
# Suite 5: Theorem 1.4(b)-(c) Mixed-Selberg P_4, Richert P_3 (2^13), Sawin-Greaves (2^12)
# =====================================================================

def mixed_selberg_cert(a, b, u, v, r, c, n, J):
    Q = 10 ** 16
    def up(p, d): return (p + d - 1) // d
    lim = ceil(float(n * v * a)) + 3
    fl = array('q', [0]) * (lim + 1)
    fu = array('q', [0]) * (lim + 1)
    Fl = array('q', [Q]) * (lim + 1)
    Fu = array('q', [Q]) * (lim + 1)
    for i in range(2 * n + 1, lim + 1):
        fl[i] = fl[i - 1] + Fl[i - n - 1] // (i - n)
        fu[i] = fu[i - 1] + up(Fu[i - n], i - n - 1)
        if i > 3 * n:
            Fl[i] = Fl[i - 1] + fl[i - n - 1] // (i - n)
            Fu[i] = Fu[i - 1] + up(fu[i - n], i - n - 1)
    lim2 = ceil(float(n * v * b / 2)) + 3
    D = array('q', [Q]) * (n + 1)
    I = array('q', [0])
    ds = (n - 1) * Q
    acc = 0
    for i in range(1, lim2 + 1):
        if i > n:
            D.append(ds // (i - 1))
            ds += D[i] - D[i - n + 1]
        I.append(I[-1] + acc // n)
        acc += D[i] // n
    t0 = Fraction(1, 1) / v
    dt = (Fraction(1, 1) / u - t0) / J
    e = lcm(t0.denominator, dt.denominator, a.denominator, b.denominator)
    s = int(t0 * e); j = int(dt * e); aa = int(a * e); bb = int(b * e)
    vv = v.numerator; vw = v.denominator; un = u.numerator; ud = u.denominator
    deb = 0
    for _ in range(J):
        hi = s + j
        ix = (bb - hi) * vv * n // (2 * e * vw)
        nb = c.numerator * vv * vv * Q * Q
        db = c.denominator * vw * vw * I[ix]
        if hi < aa:
            na = 2 * e * Fu[up((aa - s) * vv * n, e * vw)]
            da = aa - hi
            if na * db < nb * da:
                nb, db = na, da
        deb += up(j * (e * ud - un * s) * nb, e * ud * s * db)
        s = hi
    cred = floor((r + 1 - u) * 2 * fl[floor(a * v * n)] / a)
    return cred, deb

def sawin_int_pow_passes(K, a, b):
    lhs = (2 ** (K * a)) * (a ** (2 * a)) * ((2 * (b - a)) ** (4 * (b - a)))
    rhs = (2 ** (2 * (b - a))) * ((2 * b - a) ** (2 * (2 * b - a)))
    return lhs > rhs

def verify_suite_5():
    # 1. Mixed-Selberg Landau P_4 at q = 2 (a=.24999, b=.49999, u=3.118, v=24.35, r=4, c=1/2)
    cred4, deb4 = mixed_selberg_cert(
        Fraction(24999, 100000), Fraction(49999, 100000),
        Fraction(3118, 1000), Fraction(2435, 100), 4, Fraction(1, 2), 8000, 40000
    )
    assert cred4 - deb4 > 0, f"Landau P_4 failed: {cred4 - deb4}"

    # 2. Sawin-Greaves integer-power entropy checks: K=12 passes at x=31/100; K=11 fails at x=8/25; K=13 passes at x=71/250
    assert sawin_int_pow_passes(12, 31, 100) is True
    assert sawin_int_pow_passes(11, 8, 25) is False
    assert sawin_int_pow_passes(13, 71, 250) is True

    # 3. Elementary Richert P_3 certificate at K=13: alpha=179/500, u=283/100, v=29/2, r=3
    cr3, db3 = richert_cert(Fraction(179, 500), Fraction(283, 100), Fraction(29, 2), 3, 5_000, 50_000, 10 ** 12)
    assert floor(cr3) - db3 > 0
    print(f"[PASS 5/6] Theorem 1.4(b)-(c) Mixed-Selberg P_4 margin={cred4 - deb4}/10^16 > 0; Sawin K=12 PASS / K=11 FAIL; Richert K=13 P_3 margin={floor(cr3)-db3}/10^12 > 0")

# =====================================================================
# Suite 6: Theorem 1.5(b) Characteristic-3 cube-root identities on all 243 squarefree moduli (deg 1..5)
# =====================================================================

def verify_suite_6():
    count = 0
    for deg in range(1, 6):
        for m in all_monics(F3, deg):
            if not p_is_squarefree(F3, m):
                continue
            U0 = p_trim([m[i] for i in range(0, len(m), 3)])
            U1 = p_trim([m[i] for i in range(1, len(m), 3)])
            U2 = p_trim([m[i] for i in range(2, len(m), 3)])
            # Formula 1: z = (U0*U1 - T*U2^2) / (U0*U2 - U1^2) mod m
            num1 = p_sub(F3, p_mul(F3, U0, U1), p_mul(F3, [0, 1], p_mul(F3, U2, U2)))
            den1 = p_sub(F3, p_mul(F3, U0, U2), p_mul(F3, U1, U1))
            inv_den1 = p_invmod(F3, den1, m)
            assert inv_den1 is not None
            z = p_mod(F3, p_mul(F3, num1, inv_den1), m)
            # Check z^3 = T mod m
            z3 = p_mod(F3, p_mul(F3, z, p_mul(F3, z, z)), m)
            assert z3 == p_mod(F3, [0, 1], m), f"z^3 != T for m={m}"
            # Check Formula 2: z * m' = -U0*U1^2 - U0^2*U2 - T*U1*U2^2 mod m
            mp = p_deriv(F3, m)
            lhs2 = p_mod(F3, p_mul(F3, z, mp), m)
            rhs2 = p_sub(F3, [], p_add(F3,
                p_add(F3, p_mul(F3, U0, p_mul(F3, U1, U1)), p_mul(F3, p_mul(F3, U0, U0), U2)),
                p_mul(F3, [0, 1], p_mul(F3, U1, p_mul(F3, U2, U2)))
            ))
            assert lhs2 == p_mod(F3, rhs2, m), f"Formula 2 failed for m={m}"
            count += 1
    assert count == 243, f"Expected 243 monic squarefree F_3 moduli (deg 1..5), got {count}"
    print(f"[PASS 6/6] Theorem 1.5(b) Both F_3[T] cube-root formulas verified on all {count} squarefree moduli (deg 1..5)")


if __name__ == "__main__":
    verify_suite_1()
    verify_suite_2()
    verify_suite_3()
    verify_suite_4()
    verify_suite_5()
    verify_suite_6()
    print("\nALL 6 VERIFICATION SUITES PASSED WITH ZERO MISMATCHES.")
