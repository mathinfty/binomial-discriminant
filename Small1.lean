import Certificate

noncomputable section
open Finset Polynomial Matrix
open scoped BigOperators
namespace Sokal

set_option maxHeartbeats 3000000 in
lemma red_1 : red 1 = 1 := by
  let B : Matrix (Fin 2) (Fin 2) R :=
    !![1, 0;
      -q, 1]
  let t : Fin 2 → R :=
    ![1,
      1 - q]
  apply certify B t
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ _) h)
  · intro i
    fin_cases i <;> norm_num [B, q]
  · intro i j h
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at h
    norm_num [E_apply, B, Fin.sum_univ_succ, wgt, Nat.choose]
  · intro i
    rw [Matrix.mul_apply]
    fin_cases i <;> norm_num [E_apply, B, t, Fin.sum_univ_succ, wgt, Nat.choose]
    ring
  · norm_num [B, t, Fin.prod_univ_succ, common, show tri 1 = 1 by rfl, show cone 1 = 0 by rfl]

lemma pos_1 : ∀ k ≤ cone 1, 0 < (red 1).coeff k := by
  apply coeff_list_pos 1 (fun k => ([1][k]?).getD 0)
  · rw [red_1, show cone 1 = 0 by rfl]
    norm_num [sum_range_succ, q]
  · decide

end Sokal
