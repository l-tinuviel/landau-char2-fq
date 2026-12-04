import LandauChar2.Rings

/-!
# Prime-Argument Forced Factors (Char 2) and Cubic Root Formulas (Char 3)

Formalizes:
1. Theorem 1.4(a): Binary forced-factor counterexample `P^2 + (1 + T * W^2) = W^2 * (U^2 + T)`
   when `P = 1 + W * U`, and exact valuation `P^2 + T = (T + 1) * (1 + (T + 1) * U^2)`.
2. Theorem 1.5(b): Characteristic-3 rational cube-root formulas:
   - `U1^3 - T * U2^3 ≡ (U1 - z * U2)^3 (mod m)`
   - `U0 * U2 - U1^2 ≡ -(U1 - z * U2)^2 (mod m)`
   - `z * (U0 * U2 - U1^2) ≡ U0 * U1 - T * U2^2 (mod m)`
   - `z * (U1^3 - T * U2^3) ≡ -U0 * U1^2 - U0^2 * U2 - T * U1 * U2^2 (mod m)`
-/

namespace LandauChar2

universe u

section Char2PrimeArg

variable {R : Type u} [CharTwo R]

/-- **Theorem 12 (Paper C, Theorem 1.4(a) binary forced-factor obstruction)**:
In any characteristic-2 commutative ring, if `P = 1 + W * U` and `B_* = 1 + T * W^2`,
then `P^2 + B_* = W^2 * (U^2 + T)` (so `W^2 ∣ P^2 + B_*` identically). -/
theorem binary_forced_W2_divisibility (P W U T B_star : R)
    (hP : P = 1 + W * U) (hB : B_star = 1 + T * (W * W)) :
    P * P + B_star = (W * W) * (U * U + T) := by
  rw [hP, hB, char2_sq_add, CRing.one_mul]
  have hWU : (W * U) * (W * U) = (W * W) * (U * U) := by
    rw [CRing.mul_assoc W U, ← CRing.mul_assoc U W, CRing.mul_comm U W,
        CRing.mul_assoc W U, ← CRing.mul_assoc W W]
  rw [hWU, CRing.left_distrib, CRing.mul_comm (W * W) T]
  rw [CRing.add_assoc 1, ← CRing.add_assoc ((W * W) * (U * U)) 1,
      CRing.add_comm ((W * W) * (U * U)) 1, CRing.add_assoc 1,
      ← CRing.add_assoc 1 1, CharTwo.add_self, CRing.zero_add]

/-- Corollary: `W^2` divides `P^2 + B_*`. -/
theorem binary_forced_W2_dvd (P W U T B_star : R)
    (hP : P = 1 + W * U) (hB : B_star = 1 + T * (W * W)) :
    RingDvd (W * W) (P * P + B_star) :=
  ⟨U * U + T, binary_forced_W2_divisibility P W U T B_star hP hB⟩

/-- **Theorem 13 (Paper C, Theorem 1.4(b) forced factor `(T + 1) ∥ (P^2 + T)`)**:
In any characteristic-2 commutative ring, if `P = 1 + (T + 1) * U`, then
`P^2 + T = (T + 1) * (1 + (T + 1) * U^2)`. -/
theorem binary_forced_Tp1_factorization (P T U : R)
    (hP : P = 1 + (T + 1) * U) :
    P * P + T = (T + 1) * (1 + (T + 1) * (U * U)) := by
  rw [hP, char2_sq_add, CRing.one_mul]
  have hsq : ((T + 1) * U) * ((T + 1) * U) = (T + 1) * ((T + 1) * (U * U)) := by
    rw [CRing.mul_assoc (T + 1) U, ← CRing.mul_assoc U (T + 1), CRing.mul_comm U (T + 1),
        CRing.mul_assoc (T + 1) U]
  rw [hsq, CRing.left_distrib, CRing.mul_one]
  rw [CRing.add_assoc 1, CRing.add_comm ((T + 1) * ((T + 1) * (U * U))) T,
      ← CRing.add_assoc 1 T, CRing.add_comm 1 T]

end Char2PrimeArg

section Char3Cubic

variable {R : Type u} [CharThree R]

/-- **Theorem 14 (Paper C, Theorem 1.5(b) derivative cube congruence)**:
In any characteristic-3 commutative ring, if `z^3 ≡ T (mod m)`, then
`U1^3 - T * U2^3 ≡ (U1 - z * U2)^3 (mod m)`. -/
theorem char3_cubic_deriv_cube (m z T U1 U2 : R)
    (hz3 : ModEq m (z * (z * z)) T) :
    ModEq m (U1 * (U1 * U1) - T * (U2 * (U2 * U2)))
            ((U1 - z * U2) * ((U1 - z * U2) * (U1 - z * U2))) := by
  rw [char3_cube_sub]
  have hzU : (z * U2) * ((z * U2) * (z * U2)) = (z * (z * z)) * (U2 * (U2 * U2)) := by
    have hsq : (z * U2) * (z * U2) = (z * z) * (U2 * U2) := by
      rw [CRing.mul_assoc z U2, ← CRing.mul_assoc U2 z, CRing.mul_comm U2 z,
          CRing.mul_assoc z U2, ← CRing.mul_assoc z z]
    rw [hsq, CRing.mul_assoc z U2, ← CRing.mul_assoc U2 (z * z), CRing.mul_comm U2 (z * z),
        CRing.mul_assoc (z * z) U2, ← CRing.mul_assoc z (z * z)]
  rw [hzU]
  exact modEq_sub (modEq_refl m _) (modEq_mul_right m (U2 * (U2 * U2)) (modEq_symm hz3))

/-- **Theorem 15 (Paper C, Theorem 1.5(b) denominator equals `-(U1 - z*U2)^2`)**:
In any characteristic-3 commutative ring, if `U0 + z * U1 + z^2 * U2 ≡ 0 (mod m)`,
then `U0 * U2 - U1^2 ≡ -(U1 - z * U2)^2 (mod m)`. -/
theorem char3_cubic_denom_eq_neg_sq (m z U0 U1 U2 : R)
    (hlin : ModEq m (U0 + z * U1 + (z * z) * U2) 0) :
    ModEq m (U0 * U2 - U1 * U1) (-((U1 - z * U2) * (U1 - z * U2))) := by
  have hsq : -((U1 - z * U2) * (U1 - z * U2))
             = (-(z * U1 + (z * z) * U2)) * U2 - U1 * U1 := by
    have hexp : (U1 - z * U2) * (U1 - z * U2)
                = U1 * U1 + z * U1 * U2 + (z * z) * (U2 * U2) := by
      have hneg_sq : (-(z * U2)) * (-(z * U2)) = (z * U2) * (z * U2) := by
        rw [neg_mul, mul_neg, neg_neg]
      rw [CRing.sub_eq, CRing.left_distrib, right_distrib, right_distrib,
          hneg_sq, mul_neg, neg_mul, CRing.mul_comm (z * U2) U1]
      have hmid : -(U1 * (z * U2)) + -(U1 * (z * U2)) = z * U1 * U2 := by
        rw [char3_add_self_two, neg_neg, ← CRing.mul_assoc, CRing.mul_comm U1 z]
      have hlast : (z * U2) * (z * U2) = (z * z) * (U2 * U2) := by
        rw [CRing.mul_assoc z U2, ← CRing.mul_assoc U2 z, CRing.mul_comm U2 z,
            CRing.mul_assoc z U2, ← CRing.mul_assoc z z]
      rw [hlast, CRing.add_assoc (U1 * U1), ← CRing.add_assoc (-(U1 * (z * U2))) (-(U1 * (z * U2))),
          hmid, ← CRing.add_assoc (U1 * U1)]
    rw [hexp, neg_add_rev, neg_add_rev, neg_mul, right_distrib, neg_add_rev,
        CRing.mul_assoc (z * z) U2 U2, CRing.sub_eq]
    rw [CRing.add_comm (-(U1 * U1)) (-(z * U1 * U2)),
        CRing.add_assoc (-(z * U1 * U2)) (-(U1 * U1)),
        CRing.add_comm (-(U1 * U1)) (-((z * z) * (U2 * U2))),
        ← CRing.add_assoc (-(z * U1 * U2))]
  rw [hsq]
  have hU0 : ModEq m U0 (-(z * U1 + (z * z) * U2)) := by
    unfold ModEq at hlin ⊢
    rw [CRing.sub_eq, neg_zero, CRing.add_zero] at hlin
    rw [CRing.sub_eq, neg_neg, ← CRing.add_assoc]
    exact hlin
  exact modEq_sub (modEq_mul_right m U2 hU0) (modEq_refl m (U1 * U1))

/-- **Theorem 16 (Paper C, Theorem 1.5(b) first cube-root identity)**:
In any characteristic-3 commutative ring, if `z^3 ≡ T (mod m)` and
`U0 + z * U1 + z^2 * U2 ≡ 0 (mod m)`, then
`z * (U0 * U2 - U1^2) ≡ U0 * U1 - T * U2^2 (mod m)`. -/
theorem char3_cubic_formula_one (m z T U0 U1 U2 : R)
    (hz3 : ModEq m (z * (z * z)) T)
    (hlin : ModEq m (U0 + z * U1 + (z * z) * U2) 0) :
    ModEq m (z * (U0 * U2 - U1 * U1)) (U0 * U1 - T * (U2 * U2)) := by
  have h1 : ModEq m ((U0 + z * U1 + (z * z) * U2) * U1) 0 := by
    have := modEq_mul_right m U1 hlin
    rw [zero_mul] at this
    exact this
  have h2 : ModEq m ((U0 + z * U1 + (z * z) * U2) * (z * U2)) 0 := by
    have := modEq_mul_right m (z * U2) hlin
    rw [zero_mul] at this
    exact this
  have hdiff : ModEq m ((U0 + z * U1 + (z * z) * U2) * U1
                       - (U0 + z * U1 + (z * z) * U2) * (z * U2)) 0 := by
    have := modEq_sub h1 h2
    rw [sub_self] at this
    exact this
  have halg : (U0 + z * U1 + (z * z) * U2) * U1 - (U0 + z * U1 + (z * z) * U2) * (z * U2)
              = (U0 * U1 - (z * (z * z)) * (U2 * U2)) - z * (U0 * U2 - U1 * U1) := by
    rw [right_distrib, right_distrib, right_distrib, right_distrib, left_distrib_sub]
    have ht1 : (z * U1) * U1 = z * (U1 * U1) := CRing.mul_assoc z U1 U1
    have ht2 : U0 * (z * U2) = z * (U0 * U2) := by
      rw [← CRing.mul_assoc, CRing.mul_comm U0 z, CRing.mul_assoc]
    have ht3 : (z * U1) * (z * U2) = (z * z) * U2 * U1 := by
      rw [CRing.mul_assoc z U1, ← CRing.mul_assoc U1 z, CRing.mul_comm U1 z,
          CRing.mul_assoc z U1, ← CRing.mul_assoc z z, CRing.mul_comm U1 U2,
          ← CRing.mul_assoc (z * z)]
    have ht4 : (z * z) * U2 * (z * U2) = (z * (z * z)) * (U2 * U2) := by
      rw [CRing.mul_assoc (z * z) U2, ← CRing.mul_assoc U2 z, CRing.mul_comm U2 z,
          CRing.mul_assoc z U2, ← CRing.mul_assoc (z * z) z, CRing.mul_comm (z * z) z]
    rw [ht1, ht2, ht3, ht4]
    -- Both sides expand to U0*U1 + z*(U1*U1) - z*(U0*U2) - (z^3)*(U2*U2)
    rw [CRing.sub_eq, CRing.sub_eq, CRing.sub_eq, CRing.sub_eq,
        neg_add_rev, neg_add_rev, neg_add_rev, neg_neg]
    -- Cancel (z*z)*U2*U1 and -((z*z)*U2*U1) on LHS
    have hcan : U0 * U1 + z * (U1 * U1) + (z * z) * U2 * U1 +
                (-(z * (U0 * U2)) + -((z * z) * U2 * U1) + -(z * (z * z) * (U2 * U2)))
                = U0 * U1 + z * (U1 * U1) + (-(z * (U0 * U2)) + -(z * (z * z) * (U2 * U2))) := by
      rw [CRing.add_assoc (U0 * U1 + z * (U1 * U1)),
          ← CRing.add_assoc ((z * z) * U2 * U1),
          CRing.add_comm (-(z * (U0 * U2))) (-((z * z) * U2 * U1)),
          ← CRing.add_assoc ((z * z) * U2 * U1) (-((z * z) * U2 * U1)),
          CRing.add_neg, CRing.zero_add]
    rw [hcan]
    rw [CRing.add_assoc (U0 * U1),
        CRing.add_comm (-(z * (U0 * U2))) (-(z * (z * z) * (U2 * U2))),
        ← CRing.add_assoc (z * (U1 * U1)),
        CRing.add_comm (z * (U1 * U1)) (-(z * (z * z) * (U2 * U2))),
        CRing.add_assoc (-(z * (z * z) * (U2 * U2))) (z * (U1 * U1)),
        CRing.add_comm (z * (U1 * U1)) (-(z * (U0 * U2))),
        ← CRing.add_assoc (U0 * U1) (-(z * (z * z) * (U2 * U2)))]
  rw [halg] at hdiff
  -- Now hdiff says (U0*U1 - z^3*U2^2) - z*(U0*U2 - U1^2) ≡ 0 (mod m)
  have hswap : ModEq m (z * (U0 * U2 - U1 * U1)) (U0 * U1 - (z * (z * z)) * (U2 * U2)) := by
    apply modEq_symm
    unfold ModEq at hdiff ⊢
    rw [CRing.sub_eq, neg_zero, CRing.add_zero] at hdiff
    exact hdiff
  exact modEq_trans hswap (modEq_sub (modEq_refl m _) (modEq_mul_right m (U2 * U2) hz3))

/-- **Theorem 17 (Paper C, Theorem 1.5(b) second cube-root identity with `U0`-free denominator `m'`)**:
In any characteristic-3 commutative ring, if `z^3 ≡ T (mod m)` and
`U0 + z * U1 + z^2 * U2 ≡ 0 (mod m)`, then
`z * (U1^3 - T * U2^3) ≡ -(U0 * U1^2) - U0^2 * U2 - T * (U1 * U2^2) (mod m)`. -/
theorem char3_cubic_formula_two (m z T U0 U1 U2 : R)
    (hz3 : ModEq m (z * (z * z)) T)
    (hlin : ModEq m (U0 + z * U1 + (z * z) * U2) 0) :
    ModEq m (z * (U1 * (U1 * U1) - T * (U2 * (U2 * U2))))
            (-(U0 * (U1 * U1)) - (U0 * U0) * U2 - T * (U1 * (U2 * U2))) := by
  have h1 := char3_cubic_formula_one m z T U0 U1 U2 hz3 hlin
  have hd := char3_cubic_denom_eq_neg_sq m z U0 U1 U2 hlin
  have hc := char3_cubic_deriv_cube m z T U1 U2 hz3
  -- Step 1: z * (U1^3 - T*U2^3) ≡ z * (U1 - z*U2)^3 = (-(U1 - z*U2)) * (z * (-(U1 - z*U2)^2))
  --         ≡ (-(U1 - z*U2)) * (U0*U1 - T*U2^2)
  have hstep1 : ModEq m (z * (U1 * (U1 * U1) - T * (U2 * (U2 * U2))))
                        ((-(U1 - z * U2)) * (U0 * U1 - T * (U2 * U2))) := by
    have hL : ModEq m (z * (U1 * (U1 * U1) - T * (U2 * (U2 * U2))))
                      ((-(U1 - z * U2)) * (z * (-((U1 - z * U2) * (U1 - z * U2))))) := by
      have heq : (-(U1 - z * U2)) * (z * (-((U1 - z * U2) * (U1 - z * U2))))
                 = z * ((U1 - z * U2) * ((U1 - z * U2) * (U1 - z * U2))) := by
        rw [mul_neg z, neg_mul, mul_neg, neg_neg, ← CRing.mul_assoc,
            CRing.mul_comm (U1 - z * U2) z, CRing.mul_assoc]
      rw [heq]
      exact modEq_mul_left m z hc
    have hR : ModEq m ((-(U1 - z * U2)) * (z * (-((U1 - z * U2) * (U1 - z * U2)))))
                      ((-(U1 - z * U2)) * (U0 * U1 - T * (U2 * U2))) :=
      modEq_mul_left m (-(U1 - z * U2))
        (modEq_trans (modEq_mul_left m z (modEq_symm hd)) h1)
    exact modEq_trans hL hR
  -- Step 2: Expand (-(U1 - z*U2)) * (U0*U1 - T*U2^2) = -U0*U1^2 + T*U1*U2^2 + z*U2*(U0*U1 - T*U2^2)
  have hexp1 : (-(U1 - z * U2)) * (U0 * U1 - T * (U2 * U2))
               = -(U0 * (U1 * U1)) + T * (U1 * (U2 * U2))
                 + (z * U2) * (U0 * U1 - T * (U2 * U2)) := by
    rw [CRing.sub_eq U1, neg_add_rev, neg_neg, right_distrib,
        left_distrib_sub (-U1), neg_mul, neg_mul, CRing.sub_eq, neg_neg]
    have h1a : U1 * (U0 * U1) = U0 * (U1 * U1) := by
      rw [← CRing.mul_assoc, CRing.mul_comm U1 U0, CRing.mul_assoc]
    have h1b : U1 * (T * (U2 * U2)) = T * (U1 * (U2 * U2)) := by
      rw [← CRing.mul_assoc, CRing.mul_comm U1 T, CRing.mul_assoc]
    rw [h1a, h1b]
  -- Step 3: (z*U2)*(U0*U1 - T*U2^2) ≡ (z^2*U2)*(U0*U2 - U1^2) (by h1)
  have hstep2 : ModEq m ((z * U2) * (U0 * U1 - T * (U2 * U2)))
                        (((z * z) * U2) * (U0 * U2 - U1 * U1)) := by
    have heq : ((z * z) * U2) * (U0 * U2 - U1 * U1)
               = (z * U2) * (z * (U0 * U2 - U1 * U1)) := by
      rw [← CRing.mul_assoc (z * U2) z, CRing.mul_assoc z U2 z,
          CRing.mul_comm U2 z, ← CRing.mul_assoc z z U2]
    rw [heq]
    exact modEq_mul_left m (z * U2) (modEq_symm h1)
  -- Step 4: (z^2*U2) ≡ -(U0 + z*U1) (from hlin), so
  -- ((z^2*U2))*(U0*U2 - U1^2) ≡ (-U0)*(U0*U2 - U1^2) - U1*(z*(U0*U2 - U1^2))
  --                            ≡ -U0^2*U2 + U0*U1^2 - U1*(U0*U1 - T*U2^2)
  --                            = -U0^2*U2 + T*U1*U2^2
  have hz2 : ModEq m ((z * z) * U2) (-(U0 + z * U1)) := by
    unfold ModEq at hlin ⊢
    rw [CRing.sub_eq, neg_zero, CRing.add_zero] at hlin
    rw [CRing.sub_eq, neg_neg, CRing.add_comm]
    exact hlin
  have hstep3 : ModEq m (((z * z) * U2) * (U0 * U2 - U1 * U1))
                        (-((U0 * U0) * U2) + T * (U1 * (U2 * U2))) := by
    have hA : ModEq m (((z * z) * U2) * (U0 * U2 - U1 * U1))
                      ((-(U0 + z * U1)) * (U0 * U2 - U1 * U1)) :=
      modEq_mul_right m (U0 * U2 - U1 * U1) hz2
    have hsplit : (-(U0 + z * U1)) * (U0 * U2 - U1 * U1)
                  = (-((U0 * U0) * U2) + U0 * (U1 * U1))
                    - U1 * (z * (U0 * U2 - U1 * U1)) := by
      rw [neg_add_rev, right_distrib, left_distrib_sub (-U0), neg_mul, neg_mul,
          CRing.sub_eq (-(U0 * (U0 * U2))), neg_neg, ← CRing.mul_assoc U0 U0 U2,
          neg_mul, CRing.mul_comm z U1, CRing.mul_assoc U1 z, ← CRing.sub_eq]
    have hB : ModEq m ((-(U0 + z * U1)) * (U0 * U2 - U1 * U1))
                      ((-((U0 * U0) * U2) + U0 * (U1 * U1))
                       - U1 * (U0 * U1 - T * (U2 * U2))) := by
      rw [hsplit]
      exact modEq_sub (modEq_refl m _) (modEq_mul_left m U1 h1)
    have hsimp : (-((U0 * U0) * U2) + U0 * (U1 * U1)) - U1 * (U0 * U1 - T * (U2 * U2))
                 = -((U0 * U0) * U2) + T * (U1 * (U2 * U2)) := by
      rw [left_distrib_sub, CRing.sub_eq (U1 * (U0 * U1)),
          CRing.sub_eq (-((U0 * U0) * U2) + U0 * (U1 * U1)),
          neg_add_rev, neg_neg]
      have ha : U1 * (U0 * U1) = U0 * (U1 * U1) := by
        rw [← CRing.mul_assoc, CRing.mul_comm U1 U0, CRing.mul_assoc]
      have hb : U1 * (T * (U2 * U2)) = T * (U1 * (U2 * U2)) := by
        rw [← CRing.mul_assoc, CRing.mul_comm U1 T, CRing.mul_assoc]
      rw [ha, hb, CRing.add_assoc (-((U0 * U0) * U2)),
          ← CRing.add_assoc (U0 * (U1 * U1)) (-(U0 * (U1 * U1))),
          CRing.add_neg, CRing.zero_add]
    rw [hsimp] at hB
    exact modEq_trans hA hB
  -- Combine Steps 1–4 and simplify T*U1*U2^2 + T*U1*U2^2 = -(T*U1*U2^2) in char 3!
  have hcomb : ModEq m (z * (U1 * (U1 * U1) - T * (U2 * (U2 * U2))))
                       (-(U0 * (U1 * U1)) + T * (U1 * (U2 * U2))
                        + (-((U0 * U0) * U2) + T * (U1 * (U2 * U2)))) := by
    apply modEq_trans hstep1
    rw [hexp1]
    exact modEq_add (modEq_refl m _) (modEq_trans hstep2 hstep3)
  have hfin : -(U0 * (U1 * U1)) + T * (U1 * (U2 * U2))
              + (-((U0 * U0) * U2) + T * (U1 * (U2 * U2)))
              = -(U0 * (U1 * U1)) - (U0 * U0) * U2 - T * (U1 * (U2 * U2)) := by
    rw [CRing.sub_eq, CRing.sub_eq,
        CRing.add_assoc (-(U0 * (U1 * U1))),
        ← CRing.add_assoc (T * (U1 * (U2 * U2))) (-((U0 * U0) * U2)),
        CRing.add_comm (T * (U1 * (U2 * U2))) (-((U0 * U0) * U2)),
        CRing.add_assoc (-((U0 * U0) * U2)),
        char3_add_self_two, ← CRing.add_assoc (-(U0 * (U1 * U1)))]
  rw [hfin] at hcomb
  exact hcomb

end Char3Cubic

end LandauChar2
