import Odd

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

lemma odd_mix (r : ℕ) (b l h : ℕ → ℕ) (F : ℕ → P)
    (ho : ∀ i < r, h (i+1) ≤ cut (r+1) (b i) ∧ cut (r+1) (b i) ≤ l i)
    (hf : ∀ i ≤ r, Mix r (l i) (h i) (F i)) :
    Good (tri r) (block (2*r+1) F (row (r+1) b)) := by
  refine mix_columns F _ l h ?_ hf
  intro a ha
  apply odd r a b
  intro i hi
  exact ⟨(ha (i+1) hi).2.trans (ho i hi).1,(ho i hi).2.trans (ha i hi.le).1⟩

lemma reduce_even (r : ℕ) (F G Z : ℕ → P) (v : ℕ → R)
    (hc : (F 0).coeff 0 = 1)
    (h : ∀ i ≤ r, G i - F i = C (v i)*(X * Z i)) :
    block (2*(r+1)) F G =
      (∏ i ∈ range (r+1), v i) * block (2*r+1) Z (fun i => F (i+1)) := by
  have he : block (2*(r+1)) F G =
      (∏ i ∈ range (r+1), v i) * block (2*(r+1)) F (fun i => X * Z i) := by
    apply alt_change _ _ le_rfl (by omega) _ _ _ (fun i => i) (fun _ => 1) _ (by intros;omega)
    intro i hi
    simp only [shift,map_one,one_mul]
    linear_combination X^i * h i (Nat.le_of_lt_succ hi)
  rw [he,show 2*(r+1)=2*r+1+1 by omega,block_first,hc,one_mul]

/-- Paired columns with independently ordered exponents. -/
def evenDet (d : ℕ) (u v : ℕ → ℕ) :=
  block (2*d) (fun j => L (u j)^d) (fun j => L (v j)^d)

theorem ordered_pairs (r : ℕ) (u v : ℕ → ℕ)
    (h₁ : ∀ i ≤ r, v i ≤ u i) (h₂ : ∀ i < r, u (i+1) ≤ v i) :
    Good (tri (r+1)) (evenDet (r+1) u v) := by
  have ex (i : ℕ) : ∃ z : P, i ≤ r →
      Mix r (r*v i) (r*u i) z ∧
      L (v i)^(r+1) - L (u i)^(r+1) = C (1-q) * (X*z) := by
    by_cases hi : i ≤ r
    · obtain ⟨U,_,hU,_,eU,_⟩ := telescope r ((r+1)*v i) ((r+1)*u i)
        _ _ le_rfl (Nat.mul_le_mul_left _ (h₁ i hi)) le_rfl
      rw [cut_exact,cut_exact] at hU
      rw [Q_exact,Q_exact,mul_assoc] at eU
      exact ⟨U,fun _ => ⟨hU,eU⟩⟩
    exact ⟨0,fun ht => (hi ht).elim⟩
  let Z i := Classical.choose (ex i)
  have hZ i := Classical.choose_spec (ex i)
  rw [evenDet,reduce_even r _ _ Z (fun _ => 1-q) (by
    rw [← Q_exact,Q_const]) (fun i hi => (hZ i hi).2),prod_const,card_range,tri_succ]
  apply Good.more
  let b := fun i => (r+1)*u (i+1)
  have hf : (fun i => L (u (i+1))^(r+1)) = row (r+1) b := by
    funext i
    exact (Q_exact _ _).symm
  rw [hf]
  apply odd_mix r b (fun i => r*v i) (fun i => r*u i) Z _ (fun i hi => (hZ i hi).1)
  intro i hi
  simp only [b,cut_exact]
  exact ⟨le_rfl,Nat.mul_le_mul_left _ (h₂ i hi)⟩

end Sokal
