import Mathlib

/-!
# Density stability for three reciprocals over the field of two elements

The three original questions ask about the quadratic exponents (3,2), (5,4)
and (5,2). Monsky's follow-up answer gives the candidate densities for the
last two questions. Stability means the same limit on every finer residue
class modulo a power of two. The density is relative to the chosen class.

Source: https://mathoverflow.net/questions/39635/density-stability-questions-for-those-who-like-computer-calculation
Credit: @Rhonsua
-/

namespace OMA.S_mo_39635

/-- The series supported at the nonnegative exponents d*z^2-b*z, for z integral. -/
noncomputable def theta (d b : ℤ) : PowerSeries (ZMod 2) := by
  classical
  exact PowerSeries.mk fun n => if ∃ z : ℤ, (n : ℤ) = d * z ^ 2 - b * z then 1 else 0

/-- Relative density of the support of the reciprocal along a single progression. -/
def hasDensity (d b : ℤ) (e r : ℕ) (c : ℝ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ =>
      (Nat.count (fun j => PowerSeries.coeff (r + 2 ^ e * j) (theta d b)⁻¹ = 1) N : ℝ) / N)
    Filter.atTop (nhds c)

theorem main :
    (∀ e r : ℕ, 3 ≤ e → r < 2 ^ e → r % 8 = 0 → hasDensity 3 2 e r (1 / 2)) ∧
    (∀ e r : ℕ, 5 ≤ e → r < 2 ^ e →
      hasDensity 5 4 e r (if r % 8 = 7 ∨ r % 32 = 0 then 1 / 2 else 0)) ∧
    (∀ e r : ℕ, 5 ≤ e → r < 2 ^ e →
      hasDensity 5 2 e r (if r % 8 = 0 ∨ r % 32 = 25 then 1 / 2 else 0)) := by
  sorry

end OMA.S_mo_39635
