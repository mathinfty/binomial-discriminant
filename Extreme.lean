import TwoTerms

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

def edge (r a : ℕ) (j : ℕ) := Q r (r*a+j)

lemma edge_mix {r a j : ℕ} (hj : j ≤ r) :
    Mix r (r*a) (r*(a+1)) (edge r a j) := by
  apply Mix.pure _ (by omega)
  rw [Nat.mul_succ]
  omega

lemma edge_left (r a : ℕ) : edge r a 0 = L a ^ r := by
  simp [edge,Q_exact]

lemma edge_right (r a : ℕ) : edge r a r = L (a+1)^r := by
  rw [edge,← Nat.mul_succ,Q_exact]

lemma edge_diff (r a j : ℕ) (hj : j ≤ r) :
    Q (r+1) ((r+1)*a+j) - Q (r+1) ((r+1)*a+(j+1)) =
      C ((1-q)*q^a)*(X * edge r a j) := by
  rw [← add_assoc,Q_forward,child_repr r a j hj]
  have hd : ((r+1)*a+j)/(r+1) = a := by
    rw [add_comm,Nat.add_mul_div_left _ _ (show 0 < r+1 by omega),
      Nat.div_eq_of_lt (by omega),zero_add]
  rw [hd,edge]

lemma edge_sum (r a k : ℕ) (hk : k ≤ r+1) :
    Q (r+1) ((r+1)*a) - Q (r+1) ((r+1)*a+k) =
      C ((1-q)*q^a) * (X * ∑ j ∈ range k, edge r a j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    linear_combination ih (by omega) + edge_diff r a k (by omega)

lemma edge_decomp (r a : ℕ) (hr : 0 < r) :
    ∃ w, Mix r (r*a) (r*(a+1)) w ∧
      L a ^ (r+1) - L (a+1) ^ (r+1) =
        C ((1-q)*q^a) * (X * (L (a+1)^r + L a^r + w)) := by
  have aux (k : ℕ) (hk : k ≤ r) (hp : 0 < k) :
      ∃ w, Mix r (r*a) (r*(a+1)) w ∧ ∑ j ∈ range k, edge r a j = L a^r + w := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hx : k=0
      · exact ⟨0,.zero,by simp [hx,edge_left]⟩
      obtain ⟨v,hv,he⟩ := ih (by omega) (by omega)
      exact ⟨v+edge r a k, .add hv (edge_mix (by omega)), by rw [sum_range_succ,he,add_assoc]⟩
  obtain ⟨w,hw,he⟩ := aux r le_rfl hr
  refine ⟨w,hw,?_⟩
  have h := edge_sum r a (r+1) le_rfl
  rw [← Nat.mul_succ,Q_exact,Q_exact,sum_range_succ,he,edge_right] at h
  rw [h]
  ring

end Sokal
