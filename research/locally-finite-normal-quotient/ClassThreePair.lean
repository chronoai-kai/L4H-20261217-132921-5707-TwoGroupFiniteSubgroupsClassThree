import Mathlib
import Target

namespace ClassThreePair

open scoped commutatorElement

variable {G : Type*} [Group G]

private def comm (x y : G) := x⁻¹ * y⁻¹ * x * y

private theorem comm_mem_succ (n : ℕ) {x : G}
    (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries n) (y : G) :
    comm x y ∈ (⊤ : Subgroup G).lowerCentralSeries (n + 1) := by
  have h := Subgroup.lowerCentralSeries_isDescendingCentralSeries.2 x⁻¹ n
    ((⊤ : Subgroup G).lowerCentralSeries n |>.inv_mem hx) y⁻¹
  simpa only [comm, commutatorElement_def, inv_inv] using h

private theorem central_of_class_three [Group.IsNilpotent G]
    (hClass : Group.nilpotencyClass G ≤ 3) {z : G}
    (hz : z ∈ (⊤ : Subgroup G).lowerCentralSeries 2) :
    z ∈ Subgroup.center G := by
  have hBot : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hClass
  apply Subgroup.mem_center_iff.mpr
  intro g
  have h := comm_mem_succ 2 hz g
  rw [hBot, Subgroup.mem_bot] at h
  have hComm : ⁅z⁻¹, g⁻¹⁆ = 1 := by
    simpa only [comm, commutatorElement_def, inv_inv] using h
  have hInverses : Commute z⁻¹ g⁻¹ := commutatorElement_eq_one_iff_mul_comm.mp hComm
  simpa only [inv_inv] using hInverses.inv_inv.symm.eq

/-- In a group of nilpotency class at most three, the product of the square of an
element of order dividing four with an involution has order dividing four. -/
theorem square_mul_involution_pow_four [Group.IsNilpotent G]
    (hClass : Group.nilpotencyClass G ≤ 3) (x v : G) (hx : x ^ 4 = 1)
    (hv : v ^ 2 = 1) : (x ^ 2 * v) ^ 4 = 1 := by
  let d := comm x v
  let a := comm d x
  let b := comm d v
  have hd := comm_mem_succ (G := G) 0 (Subgroup.mem_top x) v
  have ha := central_of_class_three hClass (comm_mem_succ 1 hd x)
  have hb := central_of_class_three hClass (comm_mem_succ 1 hd v)
  have vInv : v⁻¹ = v := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using hv)
  have conjV : v⁻¹ * d * v = d⁻¹ := by
    change v⁻¹ * (x⁻¹ * v⁻¹ * x * v) * v = (x⁻¹ * v⁻¹ * x * v)⁻¹
    calc
      _ = v⁻¹ * x⁻¹ * v⁻¹ * x * (v * v) := by group
      _ = v⁻¹ * x⁻¹ * v * x := by rw [← pow_two, hv, mul_one, vInv]
      _ = _ := by group
  have bForm : b = (d ^ 2)⁻¹ := by
    change d⁻¹ * v⁻¹ * d * v = (d ^ 2)⁻¹
    calc
      _ = d⁻¹ * (v⁻¹ * d * v) := by group
      _ = _ := by rw [conjV, pow_two]; group
  have dTwoCentral : d ^ 2 ∈ Subgroup.center G := by
    have := (Subgroup.center G).inv_mem (show b ∈ Subgroup.center G from hb)
    simpa only [bForm, inv_inv] using this
  have conjDCentral : v⁻¹ * d ^ 2 * v = d ^ 2 := by
    have commutes := Subgroup.mem_center_iff.mp dTwoCentral v
    calc
      _ = v⁻¹ * (d ^ 2 * v) := by group
      _ = _ := by rw [← commutes, inv_mul_cancel_left]
  have conjDSquare : v⁻¹ * d ^ 2 * v = (d ^ 2)⁻¹ := by
    calc
      _ = (v⁻¹ * d * v) * (v⁻¹ * d * v) := by rw [pow_two]; group
      _ = _ := by rw [conjV, pow_two]; group
  have dFourth : d ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
    calc
      _ = d ^ 2 * (d ^ 2)⁻¹ := congrArg (d ^ 2 * ·) (conjDCentral.symm.trans conjDSquare)
      _ = _ := mul_inv_cancel _
  have conjX : x⁻¹ * d * x = d * a := by
    change x⁻¹ * d * x = d * (d⁻¹ * x⁻¹ * d * x)
    group
  have commuteDA : Commute d a := Subgroup.mem_center_iff.mp (show a ∈ Subgroup.center G from ha) d
  have aSquare : a ^ 2 = 1 := by
    have commutes := Subgroup.mem_center_iff.mp dTwoCentral x
    have eq : d ^ 2 = d ^ 2 * a ^ 2 := by
      calc
        _ = x⁻¹ * d ^ 2 * x := by rw [mul_assoc, ← commutes, inv_mul_cancel_left]
        _ = (x⁻¹ * d * x) ^ 2 := by rw [pow_two, pow_two]; group
        _ = _ := by rw [conjX, commuteDA.mul_pow]
    exact mul_left_cancel ((mul_one (d ^ 2)).trans eq) |>.symm
  have xSquareInvol : (x ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hx
  have xSquareInv : (x ^ 2)⁻¹ = x ^ 2 :=
    inv_eq_of_mul_eq_one_left (by simpa [pow_two] using xSquareInvol)
  have productSquare : (x ^ 2 * v) ^ 2 = d ^ 2 * a := by
    calc
      _ = comm (x ^ 2) v := by unfold comm; rw [xSquareInv, vInv, pow_two]; group
      _ = (x⁻¹ * d * x) * d := by dsimp [comm, d]; rw [pow_two]; group
      _ = (d * a) * d := by rw [conjX]
      _ = _ := by rw [mul_assoc, ← commuteDA.eq, ← mul_assoc, ← pow_two]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, productSquare,
    (commuteDA.pow_left 2).mul_pow, ← pow_mul, dFourth, aSquare, mul_one]

/-- A pair violating the identity cannot generate a finite subgroup under the frozen local bound. -/
theorem not_finite_pair_of_power_obstruction
    (localClass : ∀ H : Subgroup G, Finite H → Group.IsNilpotent H ∧ Group.nilpotencyClass H ≤ 3)
    (x v : G) (hx : x ^ 4 = 1) (hv : v ^ 2 = 1) (obstruction : (x ^ 2 * v) ^ 4 ≠ 1) :
    ¬Finite (Subgroup.closure ({x, v} : Set G)) := by
  intro hFinite
  let H := Subgroup.closure ({x, v} : Set G)
  let xH : H := ⟨x, Subgroup.subset_closure (by simp)⟩
  let vH : H := ⟨v, Subgroup.subset_closure (by simp)⟩
  obtain ⟨hNilpotent, hClass⟩ := localClass H hFinite
  have eq := square_mul_involution_pow_four hClass xH vH (Subtype.ext hx) (Subtype.ext hv)
  exact obstruction (congrArg Subtype.val eq)

end ClassThreePair

#print axioms ClassThreePair.square_mul_involution_pow_four
#print axioms ClassThreePair.not_finite_pair_of_power_obstruction
