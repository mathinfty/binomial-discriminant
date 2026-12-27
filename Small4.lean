import Certificate

noncomputable section
open Finset Polynomial Matrix
open scoped BigOperators
namespace Sokal

set_option maxHeartbeats 3000000 in
lemma red_4 : red 4 = (q + 2)^3*(q^2 + 2*q + 5)^2*(q^3 + 5*q + 10) := by
  let B : Matrix (Fin 8) (Fin 8) R :=
    !![1, 0, 0, 0, 0, 0, 0, 0;
      -4*q^4, 1, 0, 0, 0, 0, 0, 0;
      12*q^7, -3*q^3*(q + 1), 2, 0, 0, 0, 0, 0;
      -20*q^10*(q - 2), 2*q^6*(4*q^2 - 5*q - 5), -2*q^3*(q^2 + q - 5), 3*q - 5, 0, 0, 0, 0;
      -10*q^12*(q - 4)*(q^2 - q - 4), -4*q^8*(q + 1)*(3*q^2 - 5*q - 10), q^5*(3*q^4 + q^3 - 9*q^2 - 27*q - 40), -2*q^2*(q + 1)*(q^3 + q^2 - 4*q - 10), 2*(4*q^2 - q - 15), 0, 0, 0;
      4*q^14*(q^2 - 5*q + 10)*(q^4 + q^3 - 10*q^2 + 20), -10*q^10*(q^5 + 3*q^4 - 11*q^3 - 9*q^2 + 20*q + 20), 4*q^7*(q^6 + 3*q^5 - 6*q^4 - 10*q^3 - 5*q^2 + 15*q + 50), -q^4*(q^7 + 3*q^6 + 6*q^5 - 6*q^4 - 55*q^3 - 45*q^2 + 140*q + 100), 4*q^2*(q^5 + 3*q^4 - 25*q^2 - 5*q + 50), 2*(3*q^5 - 7*q^4 - 25*q^3 + 45*q^2 + 60*q - 100), 0, 0;
      4*q^15*(q^4 + q^3 - 10*q^2 + 20), 2*q^11*(q + 1)*(3*q^2 - 5*q - 10), 4*q^8*(q^3 + 2*q^2 + 4*q + 5), -q^5*(q + 1)*(q^4 + q^3 + 3*q^2 + 9*q + 10), 4*q^3*(q^3 + 2*q^2 + 4*q + 5), 2*q*(q + 1)*(3*q^2 - 5*q - 10), 4*(q^4 + q^3 - 10*q^2 + 20), 0;
      4*q^16*(q^4 + q^3 - 10*q^2 + 20), 2*q^12*(q + 1)*(3*q^2 - 5*q - 10), 4*q^9*(q^3 + 2*q^2 + 4*q + 5), -q^6*(q + 1)*(q^4 + q^3 + 3*q^2 + 9*q + 10), 4*q^4*(q^3 + 2*q^2 + 4*q + 5), 2*q^2*(q + 1)*(3*q^2 - 5*q - 10), 4*q*(q^4 + q^3 - 10*q^2 + 20), q^7 + 2*q^6 + 4*q^5 - 20*q^4 - 65*q^3 + 130*q^2 + 100*q - 200]
  let t : Fin 8 → R :=
    ![1,
      -4*q^3*(q - 1),
      -q^3*(3*q - 5),
      2*q^4*(q - 1)^2*(4*q^2 - q - 15),
      q^4*(3*q^5 - 7*q^4 - 25*q^3 + 45*q^2 + 60*q - 100),
      4*q^3*(q - 1)^3*(q + 2)*(q^2 + 2*q + 5)*(q^4 + q^3 - 10*q^2 + 20),
      -q^3*(q^7 + 2*q^6 + 4*q^5 - 20*q^4 - 65*q^3 + 130*q^2 + 100*q - 200),
      -(q - 1)^4*(q + 2)^2*(q^2 + 2*q + 5)*(q^3 + 5*q + 10)]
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
  · norm_num [B, t, Fin.prod_univ_succ, common, show tri 4 = 10 by rfl, show cone 4 = 10 by rfl]
    ring

lemma pos_4 : ∀ k ≤ cone 4, 0 < (red 4).coeff k := by
  apply coeff_list_pos 4 (fun k => ([2000, 5600, 7320, 6160, 3785, 1802, 695, 220, 55, 10, 1][k]?).getD 0)
  · rw [red_4, show cone 4 = 10 by rfl]
    norm_num [sum_range_succ, q]
    ring
  · decide

end Sokal
