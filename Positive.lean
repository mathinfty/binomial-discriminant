import Telescope
import AlternatingColumns

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

/-- Coefficientwise nonnegativity after removal of a fixed common power. -/
def NN (p : R) : Prop := ∀ i, 0 ≤ p.coeff i

def Good (m : ℕ) (p : R) : Prop := ∃ u : R, NN u ∧ p = (1-q)^m * u

lemma nn_zero : NN 0 := by intro i; simp
lemma nn_one : NN 1 := by
  intro i
  rw [coeff_one]
  split <;> simp

variable {m i j : ℕ} {u v p t : R}

lemma NN.add (a : NN p) (b : NN t) : NN (p+t) := by
  intro i
  rw [coeff_add]
  exact add_nonneg (a i) (b i)

lemma NN.shift (a : NN p) (k : ℕ) : NN (q^k*p) := by
  intro i
  rw [q,coeff_X_pow_mul']
  split
  · exact a _
  · simp

lemma Good.zero (m : ℕ) : Good m 0 := ⟨0,nn_zero,by rw [mul_zero]⟩

lemma Good.add (a : Good m p) (b : Good m t) : Good m (p+t) := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact ⟨u+v,hu.add hv,by ring⟩

lemma Good.shift (a : Good m p) (k : ℕ) : Good m (q^k*p) := by
  obtain ⟨u,hu,rfl⟩ := a
  exact ⟨q^k*u,hu.shift k,by ring⟩

lemma Good.more (a : Good m p) (k : ℕ) : Good (k+m) ((1-q)^k*p) := by
  obtain ⟨u,hu,rfl⟩ := a
  exact ⟨u,hu,by rw [pow_add,mul_assoc]⟩

lemma good_cancel (a : Good m ((1-q)^m * u)) : NN u := by
  obtain ⟨v,hv,h⟩ := a
  rwa [mul_left_cancel₀ (pow_ne_zero m one_sub_q_ne) h]

def tri (d : ℕ) := (d+1).choose 2
def cone (d : ℕ) := (d+1).choose 3

@[simp] lemma tri_zero : tri 0 = 0 := rfl

lemma tri_succ (d : ℕ) : tri (d+1) = d+1 + tri d := by
  unfold tri
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

lemma cone_succ (d : ℕ) : cone (d+1) = tri d + cone d := by
  unfold cone tri
  rw [Nat.choose_succ_succ]

def shift (F : ℕ → P) (i : ℕ) : P := X^i * F i

def block (n : ℕ) (F G : ℕ → P) := alt n (shift F) (shift G)


variable {n r : ℕ}
lemma shift_update (F : ℕ → P) (i : ℕ) (p : P) :
    shift (Function.update F i p) = Function.update (shift F) i (X^i * p) := by
  funext j
  by_cases he : j=i
  · subst j
    simp [shift]
  simp [he,shift]

lemma block_congr {F G F' G' : ℕ → P}
    (hf : ∀ i, 2*i < n → F i = F' i)
    (hg : ∀ i, 2*i+1 < n → G i = G' i) :
    block n F G = block n F' G' := by
  apply alt_congr
  · intro i hi; simp only [shift,hf i hi]
  · intro i hi; simp only [shift,hg i hi]

lemma block_add (F G : ℕ → P) (hi : 2*i<n) (A B : P) :
    block n (Function.update F i (A+B)) G =
      block n (Function.update F i A) G + block n (Function.update F i B) G := by
  simp only [block,shift_update,mul_add,alt_add_f _ _ hi]

lemma block_scale (F G : ℕ → P) (hi : 2*i<n) (c : R) (A : P) :
    block n (Function.update F i (C c*A)) G = c * block n (Function.update F i A) G := by
  simp only [block,shift_update,mul_left_comm (X^i) (C c),alt_scale_f _ _ hi]

lemma block_zero (F G : ℕ → P) (hi : 2*i<n) :
    block n (Function.update F i 0) G = 0 := by
  simpa using block_scale F G hi 0 0

lemma mix_column {l h : ℕ} (F G : ℕ → P) (hi : 2*i<n)
    (ok : ∀ s, l ≤ s → s ≤ h → Good m (block n (Function.update F i (Q r s)) G))
    {p : P} (hp : Mix r l h p) :
    Good m (block n (Function.update F i p) G) := by
  induction hp with
  | zero => rw [block_zero _ _ hi]; exact .zero _
  | pure s hl hh => exact ok _ hl hh
  | add _ _ ih it => rw [block_add _ _ hi]; exact ih.add it
  | scale e _ ih => rw [block_scale _ _ hi]; exact ih.shift e


lemma mix_columns (F G : ℕ → P) (l h : ℕ → ℕ)
    (pure : ∀ a : ℕ → ℕ, (∀ i ≤ r, l i ≤ a i ∧ a i ≤ h i) →
      Good m (block (2*r+1) (fun j => Q r (a j)) G))
    (hf : ∀ i ≤ r, Mix r (l i) (h i) (F i)) :
    Good m (block (2*r+1) F G) := by
  let U (k : ℕ) (a : ℕ → ℕ) (i : ℕ) := if i < k then F i else Q r (a i)
  have aux (k : ℕ) (hk : k ≤ r+1) (a : ℕ → ℕ)
      (ha : ∀ i, k ≤ i → i ≤ r → l i ≤ a i ∧ a i ≤ h i) :
      Good m (block (2*r+1) (U k a) G) := by
    induction k generalizing a with
    | zero =>
      have hu : U 0 a = fun i => Q r (a i) := by funext i; simp [U]
      rw [hu]
      exact pure a (fun i hi => ha i (Nat.zero_le _) hi)
    | succ k ih =>
      have hu : U (k+1) a = Function.update (U k a) k (F k) := by
        funext i
        by_cases hh : i=k
        · simp [hh,U]
        simp only [Function.update_of_ne hh,U,show (i<k+1)=(i<k) by exact propext (by omega)]
      rw [hu]
      refine mix_column (U k a) G (by omega) ?_ (hf k (by omega))
      intro s hs ht
      have ht' : Function.update (U k a) k (Q r s) = U k (Function.update a k s) := by
        funext i
        by_cases hh : i=k
        · simp [hh,U]
        simp [hh,U]
      rw [ht']
      apply ih (by omega)
      intro i h1 h2
      by_cases hh : i=k
      · simpa [hh] using And.intro hs ht
      rw [Function.update_of_ne hh]
      exact ha i (by omega) h2
  have ht : block (2*r+1) F G = block (2*r+1) (U (r+1) (fun _ => 0)) G := by
    apply block_congr _ (fun _ _ => rfl)
    intro i hi
    simp [U,show i<r+1 by omega]
  rw [ht]
  exact aux _ le_rfl _ (by intros; omega)

end Sokal
