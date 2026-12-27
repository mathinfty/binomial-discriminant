import Certificate

noncomputable section
open Finset Polynomial Matrix
open scoped BigOperators
namespace Sokal

set_option maxHeartbeats 3000000 in
lemma red_2 : red 2 = q + 3 := by
  let B : Matrix (Fin 4) (Fin 4) R :=
    !![1, 0, 0, 0;
      -2*q^2, 1, 0, 0;
      2*q^3, -q*(q + 1), 2, 0;
      2*q^4, -q^2*(q + 1), 2*q, q - 3]
  let t : Fin 4 → R :=
    ![1,
      -2*q*(q - 1),
      -q*(q - 3),
      -(q - 1)^2*(q + 3)]
  apply certify B t
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ _) h)
  · intro i
    fin_cases i <;> norm_num [B, q]
  · intro i j h
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at h
    all_goals norm_num [E_apply, B, Fin.sum_univ_succ, wgt, Nat.choose]
    all_goals ring
  · intro i
    rw [Matrix.mul_apply]
    fin_cases i <;> norm_num [E_apply, B, t, Fin.sum_univ_succ, wgt, Nat.choose] <;> ring
  · norm_num [B, t, Fin.prod_univ_succ, common, show tri 2 = 3 by rfl, show cone 2 = 1 by rfl]
    ring

lemma pos_2 : ∀ k ≤ cone 2, 0 < (red 2).coeff k := by
  apply coeff_list_pos 2 (fun k => ([3, 1][k]?).getD 0)
  · rw [red_2, show cone 2 = 1 by rfl]
    norm_num [sum_range_succ, q]
    ring
  · decide

end Sokal
