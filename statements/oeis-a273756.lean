import Mathlib

/-!
# Arbitrarily long prime runs for the quadratics in OEIS A273756

For each odd positive linear coefficient and each prescribed run length, the
conjecture predicts a prime constant term for which the polynomial takes prime
values at every integer from zero up to that length minus one.

Source: https://oeis.org/A273756
Credit: @Rhonsua
-/

namespace OMA.S_oeis_a273756

theorem main :
    ∀ n L : ℕ, ∃ p : ℕ, p.Prime ∧
      ∀ x : ℕ, x < L → (p + (2 * n + 1) * x + x ^ 2).Prime := by
  sorry

end OMA.S_oeis_a273756
