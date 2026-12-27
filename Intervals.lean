import Reduced

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

def Full (d : ℕ) := ∀ k ≤ cone d, 0 < (red d).coeff k

lemma cover (r : ℕ) (hr : 4 ≤ r) : tri r ≤ cone r := by
  have h := degree_identity r
  have h' := Nat.mul_le_mul_right (tri r) hr
  omega

lemma full_step (r : ℕ) (hr : 4 ≤ r) (h : Full r) : Full (r+1) := by
  intro k hk
  have h₁ := red_step r (by omega) k
  rw [coeff_sub, add_mul, one_mul, coeff_add, q, coeff_X_pow_mul'] at h₁
  have h₂ := cover r hr
  rw [cone_succ] at hk
  have h₃ := red_nn r k
  split at h₁
  · have h₄ := h (k-tri r) (by omega)
    omega
  · have h₄ := h k (by omega)
    omega

end Sokal
