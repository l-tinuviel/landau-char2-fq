import LandauChar2.Rings

/-!
# Characteristic-2 Master Kloosterman Phase Algebra & Zero-Remainder Pairing

Formalizes the core algebraic engine of Section 2 (Proposition 2.1 and Lemma 2.1):
1. `(U + V * r_l)^2 ≡ m (mod V * l)` whenever `m = U^2 + T * V^2` and `l ∣ (r_l^2 + T)`.
2. Exact prime-level coprimality equivalence `(U + V * r_l, V * l) = 1 ↔ (U, V) = 1 ∧ (m, l) = 1`.
3. Unrestricted master phase congruence `c_n * (U + V * r_l)^2 ≡ U + V * r_l (mod V * n)`.
4. Arithmetic-progression master phase congruence `c_tilde * m ≡ H * U + V * J (mod Q * V * n)`.
5. Exact degree bounds showing the discarded rational-function error has `[T^{-1}] = 0`.
6. Exact zero-remainder squarefree pairing identity `(q^D - q^(D-1)) q^L = (q^(2L-D) - q^(2L-D-1)) q^(2D-L)`.
-/

namespace LandauChar2

universe u

section MasterPhase

variable {R : Type u} [CharTwo R]

/-- **Theorem 4 (Paper C, Proposition 2.1 key congruence)**:
In any characteristic-2 commutative ring, if `m = U^2 + T * V^2` and `l ∣ (r_l^2 + T)`,
then `(U + V * r_l)^2 ≡ m (mod V * l)`. -/
theorem char2_u_plus_vr_sq_mod_Vell
    (U V r_l T l m : R)
    (hm : m = U * U + T * (V * V))
    (hr : RingDvd l (r_l * r_l + T)) :
    ModEq (V * l) ((U + V * r_l) * (U + V * r_l)) m := by
  rw [char2_modEq_iff, char2_sq_add, hm]
  have h1 : U * U + (V * r_l) * (V * r_l) + (U * U + T * (V * V))
            = (V * V) * (r_l * r_l + T) := by
    have hvr : (V * r_l) * (V * r_l) = (V * V) * (r_l * r_l) := by
      rw [CRing.mul_assoc V r_l, ← CRing.mul_assoc r_l V, CRing.mul_comm r_l V,
          CRing.mul_assoc V r_l, ← CRing.mul_assoc V V]
    rw [hvr, CRing.left_distrib, CRing.mul_comm (V * V) T]
    rw [CRing.add_assoc (U * U), ← CRing.add_assoc ((V * V) * (r_l * r_l)) (U * U),
        CRing.add_comm ((V * V) * (r_l * r_l)) (U * U),
        CRing.add_assoc (U * U), ← CRing.add_assoc (U * U) (U * U),
        CharTwo.add_self, CRing.zero_add]
  rw [h1]
  rcases hr with ⟨k, hk⟩
  refine ⟨V * k, ?_⟩
  rw [hk]
  calc (V * V) * (l * k)
      = V * (V * (l * k)) := CRing.mul_assoc V V (l * k)
    _ = V * (l * (V * k)) := by
        rw [← CRing.mul_assoc V l k, CRing.mul_comm V l, CRing.mul_assoc l V k]
    _ = (V * l) * (V * k) := (CRing.mul_assoc V l (V * k)).symm

/-- **Theorem 5 (Paper C, Eq. (2.3) part 1)**:
For any prime element `π` dividing `l`, `π ∣ (U + V * r_l) ↔ π ∣ m`. -/
theorem char2_prime_div_equiv_ell
    (π U V r_l T l m : R)
    (hprime : ∀ a b : R, RingDvd π (a * b) → RingDvd π a ∨ RingDvd π b)
    (hπl : RingDvd π l)
    (hm : m = U * U + T * (V * V))
    (hr : RingDvd l (r_l * r_l + T)) :
    RingDvd π (U + V * r_l) ↔ RingDvd π m := by
  have hmod : ModEq (V * l) ((U + V * r_l) * (U + V * r_l)) m :=
    char2_u_plus_vr_sq_mod_Vell U V r_l T l m hm hr
  have hmodπ : ModEq π ((U + V * r_l) * (U + V * r_l)) m :=
    modEq_of_dvd_mod (dvd_mul_of_dvd_right hπl V) hmod
  rw [char2_modEq_iff] at hmodπ
  constructor
  · intro hdiv
    have hsq : RingDvd π ((U + V * r_l) * (U + V * r_l)) :=
      dvd_mul_of_dvd_left hdiv (U + V * r_l)
    have hsum := dvd_add hsq hmodπ
    have hsimp : (U + V * r_l) * (U + V * r_l) + ((U + V * r_l) * (U + V * r_l) + m) = m := by
      rw [← CRing.add_assoc, CharTwo.add_self, CRing.zero_add]
    rw [hsimp] at hsum
    exact hsum
  · intro hdiv
    have hsum := dvd_add hmodπ hdiv
    have hsimp : ((U + V * r_l) * (U + V * r_l) + m) + m = (U + V * r_l) * (U + V * r_l) := by
      rw [CRing.add_assoc, CharTwo.add_self, CRing.add_zero]
    rw [hsimp] at hsum
    rcases hprime _ _ hsum with h | h <;> exact h

/-- **Theorem 6 (Paper C, Eq. (2.3) part 2)**:
For any element `π` dividing `V`, `π ∣ (U + V * r_l) ↔ π ∣ U`. -/
theorem char2_prime_div_equiv_V
    (π U V r_l : R) (hπV : RingDvd π V) :
    RingDvd π (U + V * r_l) ↔ RingDvd π U := by
  have hVr : RingDvd π (V * r_l) := dvd_mul_of_dvd_left hπV r_l
  constructor
  · intro h
    have hsum := dvd_add h hVr
    have hsimp : (U + V * r_l) + V * r_l = U := by
      rw [CRing.add_assoc, CharTwo.add_self, CRing.add_zero]
    rw [hsimp] at hsum
    exact hsum
  · intro h
    exact dvd_add h hVr

/-- **Theorem 7 (Paper C, Prop. 2.1(a) unrestricted master congruence)**:
Given `V * r_mn = U + c_n * m`, `n ∣ l`, `l ∣ (r_l^2 + T)`, and `r_mn ≡ r_l (mod n)`,
we have `c_n * (U + V * r_l)^2 ≡ U + V * r_l (mod V * n)`. -/
theorem char2_master_phase_congr
    (U V r_mn r_l T n l m c_n : R)
    (hm : m = U * U + T * (V * V))
    (hnl : RingDvd n l)
    (hr : RingDvd l (r_l * r_l + T))
    (hcn : V * r_mn = U + c_n * m)
    (hrmn : ModEq n r_mn r_l) :
    ModEq (V * n) (c_n * ((U + V * r_l) * (U + V * r_l))) (U + V * r_l) := by
  have h1 : ModEq (V * n) (c_n * m) (U + V * r_l) := by
    rw [char2_modEq_iff]
    have hcm : c_n * m = U + V * r_mn := by
      have := congrArg (U + ·) hcn.symm
      rw [← CRing.add_assoc, CharTwo.add_self, CRing.zero_add] at this
      exact this
    rw [hcm]
    have hsimp : (U + V * r_mn) + (U + V * r_l) = V * (r_mn + r_l) := by
      rw [CRing.left_distrib, CRing.add_assoc U, ← CRing.add_assoc (V * r_mn) U,
          CRing.add_comm (V * r_mn) U, CRing.add_assoc U, ← CRing.add_assoc U U,
          CharTwo.add_self, CRing.zero_add]
    rw [hsimp]
    rw [char2_modEq_iff] at hrmn
    rcases hrmn with ⟨k, hk⟩
    exact ⟨k, by rw [hk, CRing.mul_assoc]⟩
  have hVnVl : RingDvd (V * n) (V * l) := by
    rcases hnl with ⟨k, hk⟩
    exact ⟨k, by rw [hk, CRing.mul_assoc]⟩
  have h2 : ModEq (V * n) ((U + V * r_l) * (U + V * r_l)) m :=
    modEq_of_dvd_mod hVnVl
      (char2_u_plus_vr_sq_mod_Vell U V r_l T l m hm hr)
  exact modEq_trans (modEq_mul_left (V * n) c_n h2) h1

/-- **Theorem 8 (Paper C, Prop. 2.1(b) progression master congruence)**:
Given `Q * V * s_mn + c * V + H * U = c_tilde * m`, `J = c + Q * s_l`, and `s_mn ≡ s_l (mod n)`,
we have `c_tilde * m ≡ H * U + V * J (mod Q * V * n)`. -/
theorem char2_ap_master_phase_congr
    (Q V s_mn s_l c H U m c_tilde n J : R)
    (hJ : J = c + Q * s_l)
    (hct : Q * V * s_mn + c * V + H * U = c_tilde * m)
    (hs : ModEq n s_mn s_l) :
    ModEq (Q * V * n) (c_tilde * m) (H * U + V * J) := by
  rw [char2_modEq_iff, ← hct, hJ]
  have hsimp : (Q * V * s_mn + c * V + H * U) + (H * U + V * (c + Q * s_l))
               = (Q * V) * (s_mn + s_l) := by
    rw [CRing.left_distrib V c (Q * s_l), CRing.mul_comm V c,
        ← CRing.mul_assoc V Q s_l, CRing.mul_comm V Q]
    -- Cancel H * U + H * U and c * V + c * V
    have hA : (Q * V * s_mn + c * V + H * U) + (H * U + (c * V + Q * V * s_l))
              = (Q * V * s_mn + c * V) + (c * V + Q * V * s_l) := by
      rw [CRing.add_assoc (Q * V * s_mn + c * V) (H * U),
          ← CRing.add_assoc (H * U) (H * U), CharTwo.add_self, CRing.zero_add]
    have hB : (Q * V * s_mn + c * V) + (c * V + Q * V * s_l)
              = Q * V * s_mn + Q * V * s_l := by
      rw [CRing.add_assoc (Q * V * s_mn) (c * V),
          ← CRing.add_assoc (c * V) (c * V), CharTwo.add_self, CRing.zero_add]
    rw [hA, hB, ← CRing.left_distrib]
  rw [hsimp]
  rw [char2_modEq_iff] at hs
  rcases hs with ⟨k, hk⟩
  exact ⟨k, by rw [hk, CRing.mul_assoc (Q * V) n k]⟩

end MasterPhase

section DegreeBounds

/-- **Theorem 9 (Paper C, Prop. 2.1(a) error-fraction vanishing degree bound)**:
If `k < M + b - l` and `h + u < v + l`, then `h + k + u - (v + M + b) ≤ -2`. -/
theorem char2_error_fraction_deg_unrestricted (h k u v M b l : Int)
    (hk : k < M + b - l) (hhu : h + u < v + l) :
    h + k + u - (v + M + b) ≤ -2 := by
  omega

/-- **Theorem 10 (Paper C, Prop. 2.1(b) AP error-fraction vanishing degree bound)**:
If `k < M + b - l`, `c < e`, `e ≤ l`, `0 ≤ e`, and `h + u < v + l`, then both
`k + (c + v) - (e + v + M + b) ≤ -2` and `k + (h + u) - (e + v + M + b) ≤ -e - 2`. -/
theorem char2_error_fraction_deg_ap (e c h k u v M b l : Int)
    (he0 : 0 ≤ e) (hel : e ≤ l) (hc : c < e)
    (hk : k < M + b - l) (hhu : h + u < v + l) :
    k + (c + v) - (e + v + M + b) ≤ -2 ∧
    k + (h + u) - (e + v + M + b) ≤ -e - 2 := by
  omega

/-- **Theorem 11 (Paper C, Lemma 2.1(c) exact zero-remainder pairing identity)**:
For all `q ≥ 2` and `L < D ≤ 2 * L - 2`, the squarefree count identity
`(q^D - q^(D - 1)) * q^(L - D)` matches `(q^(2L - D) - q^(2L - D - 1)) * q^(D - L)`
after clearing denominators by `q^D`:
`(q^D - q^(D - 1)) * q^L = (q^(2L - D) - q^(2L - D - 1)) * q^(2D - L)`. -/
theorem zero_remainder_pairing_identity (q L D : Nat)
    (hLD : L < D) (hD2 : D + 2 ≤ 2 * L) :
    (q ^ D - q ^ (D - 1)) * q ^ L
    = (q ^ (2 * L - D) - q ^ (2 * L - D - 1)) * q ^ (2 * D - L) := by
  have h1 : q ^ D = q ^ (D - 1) * q := by
    have : D = (D - 1) + 1 := by omega
    conv => lhs; rw [this]
    exact Nat.pow_succ q (D - 1)
  have h2 : q ^ (2 * L - D) = q ^ (2 * L - D - 1) * q := by
    have : 2 * L - D = (2 * L - D - 1) + 1 := by omega
    conv => lhs; rw [this]
    exact Nat.pow_succ q (2 * L - D - 1)
  rw [h1, h2]
  have hsub1 : q ^ (D - 1) * q - q ^ (D - 1) = q ^ (D - 1) * (q - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hsub2 : q ^ (2 * L - D - 1) * q - q ^ (2 * L - D - 1) = q ^ (2 * L - D - 1) * (q - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hsub1, hsub2]
  have hL : (q ^ (D - 1) * (q - 1)) * q ^ L = (q - 1) * (q ^ (D - 1) * q ^ L) := by
    rw [Nat.mul_comm (q ^ (D - 1)) (q - 1), Nat.mul_assoc]
  have hR : (q ^ (2 * L - D - 1) * (q - 1)) * q ^ (2 * D - L)
            = (q - 1) * (q ^ (2 * L - D - 1) * q ^ (2 * D - L)) := by
    rw [Nat.mul_comm (q ^ (2 * L - D - 1)) (q - 1), Nat.mul_assoc]
  rw [hL, hR, ← Nat.pow_add, ← Nat.pow_add]
  have hexp : (D - 1) + L = (2 * L - D - 1) + (2 * D - L) := by omega
  rw [hexp]

end DegreeBounds

end LandauChar2
