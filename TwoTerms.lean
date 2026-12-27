import Pairs

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

variable {r m : ℕ} {l h : ℕ → ℕ} {G : ℕ → P}

def InBox (r : ℕ) (l h : ℕ → ℕ) (F : ℕ → P) :=
  ∀ i ≤ r, Mix r (l i) (h i) (F i)

lemma InBox.add {F T : ℕ → P} (hf : InBox r l h F) (ht : InBox r l h T) :
    InBox r l h (F+T) := fun i hi => .add (hf i hi) (ht i hi)

lemma InBox.update {F : ℕ → P} {i : ℕ} {p : P} (hf : InBox r l h F)
    (hp : Mix r (l i) (h i) p) : InBox r l h (Function.update F i p) := by
  intro j hj
  by_cases he : j=i
  · subst j; simpa using hp
  · rw [Function.update_of_ne he]
    exact hf j hj

lemma Good.plus_sub {u v w : R} (h₁ : Good m (u-v)) (h₂ : Good m (v-w)) :
    Good m (u-w) := by
  rw [show u-w = (u-v)+(v-w) by ring]
  exact h₁.add h₂

lemma block_mono (hgood : ∀ F, InBox r l h F → Good m (block (2*r+1) F G))
    {F T : ℕ → P} (hf : InBox r l h F) (ht : InBox r l h T) :
    Good m (block (2*r+1) (F+T) G - block (2*r+1) F G) := by
  let U (k i : ℕ) := if i < k then (F+T) i else F i
  have hin (k : ℕ) : InBox r l h (U k) := by
    intro i hi
    unfold U
    split
    · exact hf.add ht i hi
    · exact hf i hi
  have aux (k : ℕ) (hk : k ≤ r+1) :
      Good m (block (2*r+1) (U k) G - block (2*r+1) F G) := by
    induction k with
    | zero =>
      have he : U 0 = F := by funext i; simp [U]
      rw [he,sub_self]
      exact Good.zero m
    | succ k ih =>
      apply Good.plus_sub _ (ih (by omega))
      have eq : U (k+1) = Function.update (U k) k (U k k + T k) := by
        funext i
        by_cases hi : i=k
        · subst i; simp [U]
        simp only [Function.update_of_ne hi,U,show (i<k+1)=(i<k) by exact propext (by omega)]
      rw [eq,block_add _ _ (by omega),Function.update_eq_self,add_sub_cancel_left]
      exact hgood _ ((hin _).update (ht k (by omega)))
  have hu : block (2*r+1) (U (r+1)) G = block (2*r+1) (F+T) G := by
    apply block_congr _ (fun _ _ => rfl)
    intro i hi
    simp [U,show i<r+1 by omega]
  rw [← hu]
  exact aux _ le_rfl


lemma two_terms (hgood : ∀ F, InBox r l h F → Good m (block (2*r+1) F G))
    {A B Z : ℕ → P} (ha : InBox r l h A) (hb : InBox r l h B) (hz : InBox r l h Z) :
    Good m (block (2*r+1) (A+B+Z) G -
      (block (2*r+1) A G + block (2*r+1) B G)) := by
  apply Good.plus_sub (block_mono hgood (ha.add hb) hz)
  have eq (U V : ℕ → P) (hu : InBox r l h U) (hv : InBox r l h V) :
      Good m (block (2*r+1) (Function.update (U+V) 0 (U 0)) G -
        block (2*r+1) U G) := by
    have he : Function.update (U+V) 0 (U 0) = U + Function.update V 0 0 := by
      funext j
      by_cases hj : j = 0 <;> simp [hj]
    rw [he]
    exact block_mono hgood hu (hv.update .zero)
  have ha' := eq A B ha hb
  have hb' := eq B A hb ha
  rw [add_comm B A] at hb'
  have h0 := block_add (n:=2*r+1) (i:=0) (A+B) G (by omega) (A 0) (B 0)
  rw [show A 0 + B 0 = (A+B) 0 by rfl, Function.update_eq_self] at h0
  rw [h0,add_sub_add_comm]
  exact ha'.add hb'

end Sokal
