import Reduced
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

open Matrix

/-- Fraction-free certificate: a lower triangular multiplier with invertible
diagonal over the fraction field, and the diagonal of the upper triangular product.
The verifier only works in the polynomial ring. -/
lemma certify {d : ℕ} {p : R} (B : Matrix (Fin (2*d)) (Fin (2*d)) R) (t : Fin (2*d) → R)
    (bl : ∀ i j, i < j → B i j = 0)
    (bn : ∀ i, constantCoeff (B i i) ≠ 0)
    (el : ∀ i j, j < i → (B * E d 0) i j = 0)
    (ed : ∀ i, (B * E d 0) i i = t i)
    (ep : (∏ i, t i) = (∏ i, B i i) * (common d * p)) :
    red d = p := by
  have hb : B.IsLowerTriangular := fun i j h => bl i j h
  have he : (B * E d 0).IsUpperTriangular := fun i j h => el i j h
  have hn : B.det ≠ 0 := by
    rw [det_of_isLowerTriangular B hb]
    refine prod_ne_zero_iff.mpr (fun i _ h => bn i ?_)
    rw [h,map_zero]
  have hh := det_of_isUpperTriangular he
  simp only [ed, det_mul, ep, ← det_of_isLowerTriangular B hb] at hh
  have hD : D d = common d * p := mul_left_cancel₀ hn hh
  rw [D_factor] at hD
  exact mul_left_cancel₀ (common_ne d) hD

lemma coeff_list_pos (d : ℕ) (a : ℕ → ℕ)
    (h : red d = ∑ i ∈ range (cone d + 1), C (a i : ℤ) * X^i)
    (hp : ∀ i : Fin (cone d + 1), 0 < a i.val) :
    ∀ k ≤ cone d, 0 < (red d).coeff k := by
  intro k hk
  rw [h, finsetSum_coeff, sum_eq_single_of_mem k (mem_range.mpr (by omega)),
    coeff_C_mul_X_pow, ite_eq_left rfl]
  · exact_mod_cast (show 0 < a k from hp ⟨k,by omega⟩)
  · intro i _ hi
    rw [coeff_C_mul_X_pow, ite_eq_right hi.symm]

end Sokal
