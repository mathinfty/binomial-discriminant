import Certificate

noncomputable section
open Finset Polynomial Matrix
open scoped BigOperators
namespace Sokal

set_option maxHeartbeats 3000000 in
lemma red_3 : red 3 = (q + 2)^2*(q^2 + 2*q + 9) := by
  let B : Matrix (Fin 6) (Fin 6) R :=
    !![1, 0, 0, 0, 0, 0;
      -3*q^3, 1, 0, 0, 0, 0;
      3*q^5, -q^2*(q + 1), 1, 0, 0, 0;
      -6*q^7*(q - 3), 3*q^4*(q^2 - 2*q - 2), -q^2*(q^2 + q - 8), 3*(q - 2), 0, 0;
      3*q^8*(q - 3), 3*q^5*(q + 1), -q^3*(q^2 + q + 4), 3*q*(q + 1), 3*(q - 3), 0;
      3*q^9*(q - 3), 3*q^6*(q + 1), -q^4*(q^2 + q + 4), 3*q^2*(q + 1), 3*q*(q - 3), q^3 + q^2 - 14*q + 18]
  let t : Fin 6 → R :=
    ![1,
      -3*q^2*(q - 1),
      -q^2*(q - 2),
      3*q^2*(q - 3)*(q - 1)^2*(q + 2),
      -q^2*(q^3 + q^2 - 14*q + 18),
      -(q - 1)^3*(q + 2)*(q^2 + 2*q + 9)]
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
  · norm_num [B, t, Fin.prod_univ_succ, common, show tri 3 = 6 by rfl, show cone 3 = 4 by rfl]
    ring

lemma pos_3 : ∀ k ≤ cone 3, 0 < (red 3).coeff k := by
  apply coeff_list_pos 3 (fun k => ([36, 44, 21, 6, 1][k]?).getD 0)
  · rw [red_3, show cone 3 = 4 by rfl]
    norm_num [sum_range_succ, q]
    ring
  · decide

end Sokal
