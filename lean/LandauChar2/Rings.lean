/-!
# Rings, Divisibility, Congruence, and Frobenius Identities (Zero Dependencies)

Self-contained algebraic foundations for Paper C (`LandauChar2`):
- Commutative rings (`CRing`), characteristic 2 (`CharTwo`), characteristic 3 (`CharThree`)
- Divisibility (`RingDvd`) and congruence modulo `m` (`ModEq`)
- Universal Frobenius identities `(a + b)^2 = a^2 + b^2` (char 2) and `(a ± b)^3 = a^3 ± b^3` (char 3)
-/

namespace LandauChar2

universe u

/-- Minimal commutative ring with identity. -/
class CRing (R : Type u) extends Add R, Zero R, Neg R, Sub R, Mul R, One R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_zero : ∀ a : R, a + 0 = a
  add_comm : ∀ a b : R, a + b = b + a
  add_neg : ∀ a : R, a + (-a) = 0
  sub_eq : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  mul_comm : ∀ a b : R, a * b = b * a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

/-- Characteristic-2 commutative ring (`a + a = 0`). -/
class CharTwo (R : Type u) extends CRing R where
  add_self : ∀ a : R, a + a = 0

/-- Characteristic-3 commutative ring (`a + a + a = 0`). -/
class CharThree (R : Type u) extends CRing R where
  add_self_three : ∀ a : R, a + a + a = 0

section BasicRing

variable {R : Type u} [CRing R]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem neg_add (a : R) : (-a) + a = 0 := by
  rw [CRing.add_comm, CRing.add_neg]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, neg_add, CRing.zero_add, CRing.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← CRing.left_distrib, CRing.add_zero, CRing.add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [CRing.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a)
  rw [CRing.add_neg, h]

theorem neg_neg (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add a)

theorem neg_zero : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (CRing.add_zero 0)

theorem neg_add_rev (a b : R) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by
        rw [CRing.add_assoc a b, ← CRing.add_assoc b (-a), CRing.add_comm b (-a),
            CRing.add_assoc (-a) b, ← CRing.add_assoc a (-a)]
    _ = 0 + 0 := by rw [CRing.add_neg, CRing.add_neg]
    _ = 0 := CRing.add_zero 0

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← CRing.left_distrib, CRing.add_neg, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [CRing.mul_comm, mul_neg, CRing.mul_comm]

theorem sub_self (a : R) : a - a = 0 := by
  rw [CRing.sub_eq, CRing.add_neg]

theorem left_distrib_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [CRing.sub_eq, CRing.left_distrib, mul_neg, ← CRing.sub_eq]

theorem right_distrib_sub (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [CRing.sub_eq, right_distrib, neg_mul, ← CRing.sub_eq]

/-- Divisibility in a commutative ring. -/
def RingDvd (a b : R) : Prop := ∃ k : R, b = a * k

/-- Congruence modulo `m`: `m ∣ (a - b)`. -/
def ModEq (m a b : R) : Prop := RingDvd m (a - b)

theorem dvd_refl (a : R) : RingDvd a a := ⟨1, (CRing.mul_one a).symm⟩

theorem dvd_zero (a : R) : RingDvd a 0 := ⟨0, (mul_zero a).symm⟩

theorem dvd_mul_right (a b : R) : RingDvd a (a * b) := ⟨b, rfl⟩

theorem dvd_mul_left (a b : R) : RingDvd a (b * a) := ⟨b, CRing.mul_comm b a⟩

theorem dvd_trans {a b c : R} (h1 : RingDvd a b) (h2 : RingDvd b c) : RingDvd a c := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  exact ⟨k1 * k2, CRing.mul_assoc a k1 k2⟩

theorem dvd_add {m a b : R} (ha : RingDvd m a) (hb : RingDvd m b) : RingDvd m (a + b) := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  exact ⟨ka + kb, (CRing.left_distrib m ka kb).symm⟩

theorem dvd_neg {m a : R} (ha : RingDvd m a) : RingDvd m (-a) := by
  rcases ha with ⟨ka, rfl⟩
  exact ⟨-ka, (mul_neg m ka).symm⟩

theorem dvd_sub {m a b : R} (ha : RingDvd m a) (hb : RingDvd m b) : RingDvd m (a - b) := by
  rw [CRing.sub_eq]
  exact dvd_add ha (dvd_neg hb)

theorem dvd_mul_of_dvd_left {m a : R} (h : RingDvd m a) (b : R) : RingDvd m (a * b) := by
  rcases h with ⟨k, rfl⟩
  exact ⟨k * b, CRing.mul_assoc m k b⟩

theorem dvd_mul_of_dvd_right {m b : R} (h : RingDvd m b) (a : R) : RingDvd m (a * b) := by
  rw [CRing.mul_comm]
  exact dvd_mul_of_dvd_left h a

theorem modEq_refl (m a : R) : ModEq m a a := by
  unfold ModEq; rw [sub_self]; exact dvd_zero m

theorem modEq_symm {m a b : R} (h : ModEq m a b) : ModEq m b a := by
  unfold ModEq at h ⊢
  have hneg := dvd_neg h
  have heq : -(a - b) = b - a := by
    rw [CRing.sub_eq, neg_add_rev, neg_neg, CRing.add_comm, ← CRing.sub_eq]
  rw [heq] at hneg
  exact hneg

theorem modEq_trans {m a b c : R} (h1 : ModEq m a b) (h2 : ModEq m b c) : ModEq m a c := by
  unfold ModEq at h1 h2 ⊢
  have hsum := dvd_add h1 h2
  have heq : (a - b) + (b - c) = a - c := by
    rw [CRing.sub_eq, CRing.sub_eq, CRing.add_assoc, ← CRing.add_assoc (-b) b,
        neg_add, CRing.zero_add, ← CRing.sub_eq]
  rw [heq] at hsum
  exact hsum

theorem modEq_add {m a₁ b₁ a₂ b₂ : R} (h1 : ModEq m a₁ b₁) (h2 : ModEq m a₂ b₂) :
    ModEq m (a₁ + a₂) (b₁ + b₂) := by
  unfold ModEq at h1 h2 ⊢
  have hsum := dvd_add h1 h2
  have heq : (a₁ - b₁) + (a₂ - b₂) = (a₁ + a₂) - (b₁ + b₂) := by
    rw [CRing.sub_eq, CRing.sub_eq, CRing.sub_eq, neg_add_rev,
        CRing.add_assoc a₁ (-b₁), ← CRing.add_assoc (-b₁) a₂, CRing.add_comm (-b₁) a₂,
        CRing.add_assoc a₂ (-b₁), ← CRing.add_assoc a₁ a₂]
  rw [heq] at hsum
  exact hsum

theorem modEq_sub {m a₁ b₁ a₂ b₂ : R} (h1 : ModEq m a₁ b₁) (h2 : ModEq m a₂ b₂) :
    ModEq m (a₁ - a₂) (b₁ - b₂) := by
  unfold ModEq at h1 h2 ⊢
  have hdiff := dvd_sub h1 h2
  have heq : (a₁ - b₁) - (a₂ - b₂) = (a₁ - a₂) - (b₁ - b₂) := by
    rw [CRing.sub_eq (a₁ - b₁), CRing.sub_eq a₁ b₁, CRing.sub_eq a₂ b₂,
        CRing.sub_eq (a₁ - a₂), CRing.sub_eq a₁ a₂, CRing.sub_eq b₁ b₂,
        neg_add_rev, neg_neg, neg_add_rev, neg_neg,
        CRing.add_assoc a₁ (-b₁), ← CRing.add_assoc (-b₁) (-a₂), CRing.add_comm (-b₁) (-a₂),
        CRing.add_assoc (-a₂) (-b₁), ← CRing.add_assoc a₁ (-a₂)]
  rw [heq] at hdiff
  exact hdiff

theorem modEq_mul_left (m c : R) {a b : R} (h : ModEq m a b) : ModEq m (c * a) (c * b) := by
  unfold ModEq at h ⊢
  rw [← left_distrib_sub]
  exact dvd_mul_of_dvd_right h c

theorem modEq_mul_right (m c : R) {a b : R} (h : ModEq m a b) : ModEq m (a * c) (b * c) := by
  rw [CRing.mul_comm a c, CRing.mul_comm b c]
  exact modEq_mul_left m c h

theorem modEq_mul {m a₁ b₁ a₂ b₂ : R} (h1 : ModEq m a₁ b₁) (h2 : ModEq m a₂ b₂) :
    ModEq m (a₁ * a₂) (b₁ * b₂) :=
  modEq_trans (modEq_mul_right m a₂ h1) (modEq_mul_left m b₁ h2)

theorem modEq_of_dvd_mod {m d a b : R} (hd : RingDvd d m) (h : ModEq m a b) : ModEq d a b :=
  dvd_trans hd h

theorem modEq_zero_iff_dvd (m a : R) : ModEq m a 0 ↔ RingDvd m a := by
  unfold ModEq
  rw [CRing.sub_eq, neg_zero, CRing.add_zero]

end BasicRing

section CharTwoId

variable {R : Type u} [CharTwo R]

theorem char2_neg_eq (a : R) : -a = a :=
  neg_eq_of_add_eq_zero (CharTwo.add_self a)

theorem char2_sub_eq_add (a b : R) : a - b = a + b := by
  rw [CRing.sub_eq, char2_neg_eq]

/-- **Theorem 1 (Characteristic-2 Frobenius additivity)**: `(a + b)^2 = a^2 + b^2`. -/
theorem char2_sq_add (a b : R) : (a + b) * (a + b) = a * a + b * b := by
  rw [CRing.left_distrib, right_distrib, right_distrib, CRing.mul_comm b a]
  rw [CRing.add_assoc (a * a), ← CRing.add_assoc (a * b) (a * b),
      CharTwo.add_self, CRing.zero_add]

theorem char2_modEq_iff (m a b : R) : ModEq m a b ↔ RingDvd m (a + b) := by
  unfold ModEq; rw [char2_sub_eq_add]

end CharTwoId

section CharThreeId

variable {R : Type u} [CharThree R]

theorem char3_add_self_two (a : R) : a + a = -a := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← CRing.add_assoc, CharThree.add_self_three]

/-- **Theorem 2 (Characteristic-3 Frobenius additivity)**: `(a + b)^3 = a^3 + b^3`. -/
theorem char3_cube_add (a b : R) :
    (a + b) * ((a + b) * (a + b)) = a * (a * a) + b * (b * b) := by
  have h2 : (a + b) * (a + b) = a * a + (a * b + a * b) + b * b := by
    rw [CRing.left_distrib, right_distrib, right_distrib, CRing.mul_comm b a]
    rw [CRing.add_assoc (a * a), CRing.add_assoc (a * a), ← CRing.add_assoc (a * b) (a * b),
        ← CRing.add_assoc (a * a)]
  have h2' : (a + b) * (a + b) = a * a + (-(a * b)) + b * b := by
    rw [h2, char3_add_self_two]
  rw [h2', right_distrib, CRing.left_distrib, CRing.left_distrib,
      CRing.left_distrib, CRing.left_distrib]
  -- Simplify cross terms using `x + (-x) = 0`:
  have hab1 : a * (-(a * b)) + b * (a * a) = 0 := by
    rw [mul_neg]
    have heq : b * (a * a) = a * (a * b) := by
      rw [CRing.mul_comm b (a * a), CRing.mul_assoc a a b]
    rw [heq, neg_add]
  have hab2 : a * (b * b) + b * (-(a * b)) = 0 := by
    rw [mul_neg]
    have heq : b * (a * b) = a * (b * b) := by
      rw [← CRing.mul_assoc, CRing.mul_comm b a, CRing.mul_assoc]
    rw [heq, CRing.add_neg]
  have hrearr :
      a * (a * a) + a * (-(a * b)) + a * (b * b) + (b * (a * a) + b * (-(a * b)) + b * (b * b))
      = a * (a * a) + ((a * (-(a * b)) + b * (a * a)) + (a * (b * b) + b * (-(a * b)))) + b * (b * b) := by
    have hswap1 : a * (b * b) + (b * (a * a) + b * (-(a * b)))
                  = b * (a * a) + (a * (b * b) + b * (-(a * b))) := by
      rw [← CRing.add_assoc, CRing.add_comm (a * (b * b)) (b * (a * a)), CRing.add_assoc]
    rw [← CRing.add_assoc (a * (a * a) + a * (-(a * b)) + a * (b * b)),
        CRing.add_assoc (a * (a * a) + a * (-(a * b))),
        hswap1,
        CRing.add_assoc (a * (a * a)) (a * (-(a * b))),
        ← CRing.add_assoc (a * (-(a * b))) (b * (a * a))]
  rw [hrearr, hab1, hab2, CRing.add_zero, CRing.add_zero]

/-- **Theorem 3 (Characteristic-3 Frobenius subtraction)**: `(a - b)^3 = a^3 - b^3`. -/
theorem char3_cube_sub (a b : R) :
    (a - b) * ((a - b) * (a - b)) = a * (a * a) - b * (b * b) := by
  rw [CRing.sub_eq, char3_cube_add]
  have hnb : (-b) * ((-b) * (-b)) = -(b * (b * b)) := by
    rw [mul_neg (-b) b, neg_mul b b, neg_neg, neg_mul b (b * b)]
  rw [hnb, ← CRing.sub_eq]

end CharThreeId

end LandauChar2
