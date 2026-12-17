import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

namespace InvolutionEngel

variable {G : Type*} [Group G]

def delta (x a : G) : G := x⁻¹ * a⁻¹ * x * a

def iterate (x a : G) : ℕ → G
  | 0 => x
  | n + 1 => delta (iterate x a n) a

private theorem inv_involution (a : G) (square : a ^ 2 = 1) : a⁻¹ = a :=
  inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using square)

theorem iterate_succ_zpow (x a : G) (square : a ^ 2 = 1) (n : ℕ) :
    iterate x a (n + 1) = delta x a ^ ((-2 : ℤ) ^ n) := by
  have ha := inv_involution a square
  let u := delta x a
  have hu : a⁻¹ * u * a = u⁻¹ := by
    dsimp [u, delta]
    rw [ha]
    have hmul : a * a = 1 := by simpa only [pow_two] using square
    simp only [mul_inv_rev, ha]
    calc
      a * (x⁻¹ * a * x * a) * a = a * x⁻¹ * a * x * (a*a) := by group
      _ = _ := by simp [hmul, mul_assoc]
  have conjugate (k : ℤ) : a⁻¹ * u ^ k * a = (u⁻¹) ^ k := by
    let c := MulAut.conj a⁻¹
    have hc : c u = u⁻¹ := by simpa [c, MulAut.conj_apply] using hu
    have hmap : c (u ^ k) = (u⁻¹) ^ k := by rw [map_zpow, hc]
    simpa [c, MulAut.conj_apply] using hmap
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    change delta (iterate x a (n + 1)) a = u ^ ((-2 : ℤ) ^ (n + 1))
    rw [ih, pow_succ, zpow_mul]
    let k := (-2 : ℤ) ^ n
    change delta (u ^ k) a = (u ^ k) ^ (-2 : ℤ)
    calc
      delta (u ^ k) a = (u ^ k)⁻¹ * (a⁻¹ * u ^ k * a) := by
        simp [delta, mul_assoc]
      _ = (u ^ k)⁻¹ * (u ^ k)⁻¹ := by rw [conjugate, inv_zpow]
      _ = (u ^ k) ^ (-2 : ℤ) := by
        rw [show (-2 : ℤ) = -(2 : ℤ) by decide, zpow_neg, zpow_ofNat, pow_two, mul_inv_rev]

theorem fourth_iterate_eq_one_iff (x a : G) (square : a ^ 2 = 1) :
    iterate x a 4 = 1 ↔ delta x a ^ (8 : ℕ) = 1 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, iterate_succ_zpow x a square]
  rw [show (-2 : ℤ) ^ 3 = -(8 : ℤ) by decide, zpow_neg, zpow_ofNat, inv_eq_one]

theorem involutions_left_four_engel
    (products : ∀ a b : G, a ^ 2 = 1 → b ^ 2 = 1 → (a * b) ^ 8 = 1)
    (a : G) (square : a ^ 2 = 1) (x : G) :
    iterate x a 4 = 1 := by
  apply (fourth_iterate_eq_one_iff x a square).mpr
  have ha := inv_involution a square
  let b := x⁻¹ * a * x
  have bsq : b ^ 2 = 1 := by
    dsimp [b]
    calc
      (x⁻¹ * a * x) ^ 2 = x⁻¹ * (a ^ 2) * x := by simp only [pow_two]; group
      _ = 1 := by rw [square, mul_one, inv_mul_cancel]
  change (x⁻¹ * a⁻¹ * x * a) ^ 8 = 1
  rw [ha]
  exact products b a bsq square

end InvolutionEngel

#print axioms InvolutionEngel.involutions_left_four_engel
