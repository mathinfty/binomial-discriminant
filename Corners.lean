import Positive

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

variable {r n i j : ℕ}

lemma block_first (F G : ℕ → P) (n : ℕ) :
    block (n+1) F (fun i => X * G i) = (F 0).coeff 0 * block n G (fun i => F (i+1)) := by
  unfold block
  rw [alt_first (F' := shift G) (G' := shift (fun i => F (i+1)))]
  · simp [shift]
  · intro i _
    simp only [shift,pow_succ]
    ring
  · intro i _
    simp only [shift]
    ring

lemma block_last (F G : ℕ → P) (r : ℕ)
    (hf : ∀ i < r, (F i).natDegree ≤ r) (hg : ∀ i < r, (G i).natDegree ≤ r) :
    block (2*r+1) F G = (F r).coeff r * block (2*r) F G := by
  unfold block alt
  rw [detP_last, pair_even,shift,coeff_X_pow_mul',
      ite_eq_left (show r ≤ 2*r by omega),show 2*r-r=r by omega]
  intro k hk
  obtain ⟨i,rfl|rfl⟩ := parity k
  · rw [pair_even,shift,coeff_X_pow_mul',ite_eq_left (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hf i (by omega)) (by omega))
  · rw [pair_odd,shift,coeff_X_pow_mul',ite_eq_left (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hg i (by omega)) (by omega))

lemma block_reduce (F G : ℕ → P) (r : ℕ) (hr : 0 < r)
    (hf : ∀ i < r, (F i).natDegree ≤ r)
    (hg : ∀ i < r, (X * G i).natDegree ≤ r) :
    block (2*r+1) F (fun i => X * G i) =
      (F r).coeff r * ((F 0).coeff 0 * block (2*r-1) G (fun i => F (i+1))) := by
  rw [block_last _ _ _ hf hg]
  have he : 2*r = (2*r-1)+1 := by omega
  exact congrArg ((F r).coeff r * ·) (by simpa only [← he] using block_first F G (2*r-1))


lemma mix_degree {p : P} {l h : ℕ} (hp : Mix r l (cut (r+1) h) p) :
    p.natDegree ≤ r := by
  generalize ht : cut (r+1) h = b at hp
  induction hp with
  | zero => simp
  | pure s _ hs =>
    cases r with
    | zero =>
      have hh : b=0 := by simpa [cut,child] using ht.symm
      rw [show s=0 by omega]
      simp
    | succ r => exact (natDegree_Q _ _ (by omega)).le
  | add _ _ ih it => exact (natDegree_add_le _ _).trans (max_le ih it)
  | scale _ _ ih =>
    exact (natDegree_mul_le.trans (by simpa using ih))

lemma odd_subtract (r : ℕ) (F G Z : ℕ → P) (u : ℕ → R)
    (he : ∀ i < r, G i - F i - C (u i) * (X * F (i+1)) =
      C (1-q) * (X * Z i)) :
    block (2*r+1) F G = (1-q)^r * block (2*r+1) F (fun i => X * Z i) := by
  unfold block
  rw [alt_sub (2*r+1) r (by omega) le_rfl (shift F) (shift G) (fun i => i)
    (fun _ => 1) (by intros; omega)]
  have eq := alt_change (2*r+1) r (by omega) le_rfl (shift F)
    (fun i => shift G i - C 1 * shift F i) (shift (fun i => X * Z i))
    (fun i => i+1) u (fun _ => 1-q) (by intros;omega)
  rw [eq,prod_const,card_range]
  intro i hi
  simp only [shift,map_one,one_mul,pow_succ]
  linear_combination X^i * he i hi

end Sokal
