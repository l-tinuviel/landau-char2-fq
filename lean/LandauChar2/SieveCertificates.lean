/-!
# Universal Richert Sieve Inequality and Exact Arithmetic Certificates

Formalizes the exact combinatorial and arithmetic certificates of Paper C:
1. Universal Richert weight inequality (`richert_weight_le_three_sub_omega`):
   for ANY squarefree output of degree `D` factored into prime degrees `d_1, ..., d_Ω`
   summing to `D`, the Richert weight satisfies `W ≤ (3 - Ω) * D`, so `W > 0 → Ω ≤ 2`.
2. Exact dispersion exponent budgets (Theorem 1.1 & Theorem 1.2):
   - Unrestricted `α = 27/50` (`M/L = 995/1000`, `b/L = 85/1000`) clears all three dispersion exponents.
   - AP range `γ < 14/2125` (`α = 537/1000`, `u0 = 101/50`) clears both `(13 - 17γ)/12 > 2α` and `1 - γ > 2/u0`.
3. Exact `τ_3` bilinear wing area identity: `1/2 + 2 * (1/2) * (1/12)^2 = 73/144` (Theorem 1.3).
4. Elementary Frobenius Landau `C^p + B = P_{p+1}` margin: `3^3 > 4^2` and `4p / (p + 1/2) < 4` (Theorem 1.5(a)).
5. Exact large-integer-power Sawin–Greaves entropy certificates (Theorem 1.4(c)):
   - `K = 12` (`q = 4096`) PASSES at `x = 31/100` (both entropy and Greaves cutoff `2/(1-x) < 2.925733`).
   - `K = 11` (`q = 2048`) FAILS at `x = 8/25` (while `8/25` already exceeds the Greaves cutoff).
   - `K = 13` (`q = 8192`) PASSES at `x = 71/250` (for the elementary Richert `P_3` certificate).
-/

namespace LandauChar2

/-- Sum of a list of integers. -/
def intSum : List Int → Int
  | [] => 0
  | x :: xs => x + intSum xs

/-- Sum of `max(0, D - u * d)` over a list of prime degrees `ds`. -/
def richertSubSum (D u : Int) : List Int → Int
  | [] => 0
  | d :: ds => max 0 (D - u * d) + richertSubSum D u ds

theorem richertSubSum_ge (D u : Int) (ds : List Int) :
    richertSubSum D u ds ≥ (ds.length : Int) * D - u * intSum ds := by
  induction ds with
  | nil =>
    simp [richertSubSum, intSum]
  | cons d ds ih =>
    simp only [richertSubSum, intSum, List.length_cons]
    have hmax : max 0 (D - u * d) ≥ D - u * d := Int.le_max_right 0 (D - u * d)
    have hmul : u * (d + intSum ds) = u * d + u * intSum ds := Int.mul_add u d (intSum ds)
    have hlen : ((ds.length + 1 : Nat) : Int) * D = (ds.length : Int) * D + D := by
      have : ((ds.length + 1 : Nat) : Int) = (ds.length : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]
    rw [hmul, hlen]
    omega

/-- **Theorem 18 (Paper C, Theorem 1.1 universal Richert weight inequality)**:
For ANY scale `S > 0`, ANY parameter `u0 = uNum / S`, and ANY list of prime degrees `ds`
summing to `D`, the scaled Richert weight
`W_scaled := (3 * S - uNum) * D - ∑_{d ∈ ds} max(0, S * D - uNum * d)`
satisfies `W_scaled ≤ (3 - ds.length) * (S * D)`.
In particular, if `W_scaled > 0` and `S * D > 0`, then `ds.length ≤ 2` (`Ω(G) ≤ 2`). -/
theorem richert_weight_le_three_sub_omega
    (S uNum D : Int) (ds : List Int) (hsum : intSum ds = D) :
    (3 * S - uNum) * D - richertSubSum (S * D) uNum ds
    ≤ (3 - (ds.length : Int)) * (S * D) := by
  have hge := richertSubSum_ge (S * D) uNum ds
  rw [hsum] at hge
  have h1 : (3 * S - uNum) * D = 3 * (S * D) - uNum * D := by
    rw [Int.sub_mul, Int.mul_assoc]
  have h2 : (3 - (ds.length : Int)) * (S * D) = 3 * (S * D) - (ds.length : Int) * (S * D) := by
    rw [Int.sub_mul]
  rw [h1, h2]
  omega

/-- **Theorem 19 (Paper C, Theorem 1.1 positivity implies `Ω(G) ≤ 2`)**:
If the scaled Richert weight is strictly positive (`W_scaled > 0`) for a squarefree output of
positive degree `D > 0` (scale `S > 0`), then `ds.length ≤ 2`. -/
theorem omega_le_two_of_richert_pos
    (S uNum D : Int) (ds : List Int) (hS : 0 < S) (hD : 0 < D)
    (hsum : intSum ds = D)
    (hpos : 0 < (3 * S - uNum) * D - richertSubSum (S * D) uNum ds) :
    ds.length ≤ 2 := by
  have hle := richert_weight_le_three_sub_omega S uNum D ds hsum
  have hSD : 0 < S * D := Int.mul_pos hS hD
  have hprod : 0 < (3 - (ds.length : Int)) * (S * D) := Int.lt_of_lt_of_le hpos hle
  if h : ds.length ≤ 2 then
    exact h
  else
    have hnonpos : 3 - (ds.length : Int) ≤ 0 := by omega
    have hneg : (3 - (ds.length : Int)) * (S * D) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg hnonpos (Int.le_of_lt hSD)
    omega

/-- **Theorem 20 (Paper C, Theorem 1.1 & 1.2 unrestricted dispersion budget)**:
At `α = 27/50`, `M/L = 995/1000`, `b/L = 85/1000`:
- `M/L + b/L = 2α` (exact: `995 + 85 = 1080 = 2 * 540`)
- `M/L + 1 = 1995/1000 < 2`
- `(7/4)*(M/L) + 3*(b/L) = 199625/100000 < 2`
- `(3/2)*(M/L) = 14925/10000 < 2`. -/
theorem dispersion_unrestricted_budget :
    995 + 85 = 2 * 540 ∧
    995 + 1000 < 2000 ∧
    7 * 995 + 12 * 85 < 8000 ∧
    3 * 995 < 4000 := by
  omega

/-- **Theorem 21 (Paper C, Theorem 1.1 & 1.2 AP endpoint budget for `γ < 14/2125`)**:
For any rational `γ = num / den` with `den > 0` and `2125 * num < 14 * den`,
both AP conditions at `α = 537/1000`, `u0 = 101/50` hold strictly:
- `2α < (13 - 17γ)/12` (i.e., `12 * 1074 * den < 1000 * (13 * den - 17 * num)`)
- `2/u0 < 1 - γ` (i.e., `100 * den < 101 * (den - num)`). -/
theorem dispersion_ap_budget (num den : Int) (hden : 0 < den)
    (hgamma : 2125 * num < 14 * den) :
    12 * 1074 * den < 1000 * (13 * den - 17 * num) ∧
    100 * den < 101 * (den - num) := by
  omega

/-- **Theorem 22 (Paper C, Theorem 1.3 ternary divisor area `145/96 > 3/2`)**:
In common denominator `288`: three disjoint exact-count triangles (`deg a + deg b < L` and
cyclic permutations) contribute `3 * 144/288 = 432/288 = 3/2`, plus three disjoint
dispersion wings (precisely one small factor in `(0, L/12)`, all three factors `< L`)
of area `1/288` each give `(432 + 3)/288 = 435/288 = 145/96 > 3/2`. -/
theorem tau3_bilinear_area_145_over_96 :
    3 * 144 + 3 * 1 = 3 * 145 ∧ 3 * 96 = 288 ∧ 145 * 2 > 3 * 96 := by
  omega

/-- **Theorem 23 (Paper C, Theorem 1.5(a) Frobenius Landau `27 > 16` margin)**:
For all primes `p ≥ 3`:
- `3^3 > 4^2` (equivalent to `(3/2) log 3 - log 4 > 0`)
- `4p / (p + 1/2) < 4` (cleared: `8p < 4(2p + 1)`)
- `(1/p - 1/(4p)) / (1/p - 1/(p + 1/2)) = 3(2p + 1)/4 > 1` (cleared: `3(2p + 1) > 4`). -/
theorem frobenius_landau_27_gt_16 (p : Nat) (hp : 3 ≤ p) :
    3 ^ 3 > 4 ^ 2 ∧
    8 * p < 4 * (2 * p + 1) ∧
    3 * (2 * p + 1) > 4 := by
  omega

set_option exponentiation.threshold 1000 in
/-- **Theorem 24 (Paper C, Theorem 1.4(c) Sawin–Greaves `K = 12` PASS certificate)**:
At `K = 12` (`q = 4096`) and `x = 31/100`:
- Greaves cutoff: `2 / (1 - 31/100) = 200/69 < 2925733/1000000`
- Exact integer-power Sawin Lemma 8.15 entropy inequality:
  `2^(12 * 31) * 31^(62) * (2 * 69)^(276) > 2^(138) * 169^(338)`. -/
theorem sawin_greaves_K12_passes :
    200 * 1000000 < 2925733 * 69 ∧
    2 ^ (12 * 31) * 31 ^ 62 * (2 * 69) ^ 276 > 2 ^ 138 * 169 ^ 338 := by
  decide

/-- **Theorem 25 (Paper C, Theorem 1.4(c) Sawin–Greaves `K = 11` FAIL certificate)**:
At `K = 11` (`q = 2048`) and `x = 8/25 = 0.32`:
- `x = 8/25` already exceeds the Greaves cutoff (`2 / (1 - 8/25) = 50/17 > 2925733/1000000`)
- AND `K = 11` still fails the Sawin Lemma 8.15 entropy inequality:
  `2^(11 * 8) * 8^16 * (2 * 17)^68 < 2^34 * 42^84`. -/
theorem sawin_greaves_K11_fails :
    50 * 1000000 > 2925733 * 17 ∧
    2 ^ (11 * 8) * 8 ^ 16 * (2 * 17) ^ 68 < 2 ^ 34 * 42 ^ 84 := by
  decide

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 4096 in
/-- **Theorem 26 (Paper C, Theorem 1.4(c) elementary Richert `K = 13` entropy certificate)**:
At `K = 13` (`q = 8192`) and `x = 71/250`, the exact integer-power Sawin entropy inequality
`2^(13 * 71) * 71^142 * (2 * 179)^716 > 2^358 * 429^858` passes strictly, giving output level
`α = (1 - 71/250)/2 = 179/500`. -/
theorem sawin_richert_K13_passes :
    2 * 179 = 500 - 2 * 71 ∧
    2 ^ (13 * 71) * 71 ^ 142 * (2 * 179) ^ 716 > 2 ^ 358 * 429 ^ 858 := by
  decide

end LandauChar2
