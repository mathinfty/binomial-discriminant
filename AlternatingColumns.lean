import Columns

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

open Matrix

def pair (F G : ℕ → P) (j : ℕ) : P := if j%2=0 then F (j/2) else G (j/2)
def alt (n : ℕ) (F G : ℕ → P) : R := detP n (pair F G)

@[simp] lemma pair_even (F G : ℕ → P) (i : ℕ) : pair F G (2*i) = F i := by
  simp [pair]
@[simp] lemma pair_odd (F G : ℕ → P) (i : ℕ) : pair F G (2*i+1) = G i := by
  simp [pair,Nat.add_mod,show (2*i+1)/2=i by omega]
@[simp] lemma pair_zero (F G : ℕ → P) : pair F G 0 = F 0 := by rfl

lemma parity (i : ℕ) : ∃ j : ℕ, i = 2*j ∨ i = 2*j+1 := by
  exact ⟨i/2,by omega⟩

variable {n i j m : ℕ} {F G F' G' : ℕ → P}

lemma alt_congr (hf : ∀ i, 2*i < n → F i = F' i)
    (hg : ∀ i, 2*i+1 < n → G i = G' i) : alt n F G = alt n F' G' := by
  apply detP_congr
  intro k hk
  obtain ⟨i, rfl|rfl⟩ := parity k
  · simp [hf i hk]
  · simp [hg i hk]

lemma pair_u₁ (F G : ℕ → P) (i : ℕ) (p : P) :
    pair (Function.update F i p) G = Function.update (pair F G) (2*i) p := by
  funext k
  obtain ⟨j,rfl|rfl⟩ := parity k
  · by_cases he : j=i
    · simp [he]
    · simp [he,show 2*j≠2*i by omega]
  · rw [Function.update_of_ne (show 2*j+1≠2*i by omega)]
    simp

lemma pair_u₂ (F G : ℕ → P) (i : ℕ) (p : P) :
    pair F (Function.update G i p) = Function.update (pair F G) (2*i+1) p := by
  funext k
  obtain ⟨j,rfl|rfl⟩ := parity k
  · rw [Function.update_of_ne (show 2*j≠2*i+1 by omega)]
    simp
  · by_cases he : j=i
    · simp [he]
    · simp [he]

lemma alt_add_f (F G : ℕ → P) (hi : 2*i<n) (p t : P) :
    alt n (Function.update F i (p+t)) G = alt n (Function.update F i p) G +
      alt n (Function.update F i t) G := by
  simp only [alt,pair_u₁,detP_add _ hi]

lemma alt_scale_f (F G : ℕ → P) (hi : 2*i<n) (v : R) (p : P) :
    alt n (Function.update F i (C v*p)) G = v * alt n (Function.update F i p) G := by
  simp only [alt,pair_u₁,detP_scale _ hi]

lemma alt_scale_g (F G : ℕ → P) (hi : 2*i+1<n) (v : R) (p : P) :
    alt n F (Function.update G i (C v*p)) = v * alt n F (Function.update G i p) := by
  simp only [alt,pair_u₂,detP_scale _ hi]

lemma alt_elim (F G : ℕ → P) (hi : 2*i+1<n) (hj : 2*j<n) (v : R) :
    alt n F (Function.update G i (G i - C v*F j)) = alt n F G := by
  rw [alt,pair_u₂,alt]
  simpa only [pair_odd,pair_even] using
    detP_shift (pair F G) hi hj (by omega) v

lemma alt_first (hf : ∀ i, 2*i+1 < n → F (i+1) = X * G' i)
    (hg : ∀ i, 2*i < n → G i = X * F' i) :
    alt (n+1) F G = (F 0).coeff 0 * alt n F' G' := by
  unfold alt
  rw [detP_first (G := pair F' G'),pair_zero]
  intro k hk
  obtain ⟨i,rfl|rfl⟩ := parity k
  · rw [pair_odd,pair_even,hg i hk]
  · rw [show 2*i+1+1=2*(i+1) by omega,pair_even,pair_odd,hf i hk]


lemma alt_change (n m : ℕ) (hn : 2*m ≤ n) (hn' : n ≤ 2*m+1)
    (F G T : ℕ → P) (j : ℕ → ℕ) (v w : ℕ → R)
    (hj : ∀ i < m, 2*j i < n) (he : ∀ i < m, G i - C (v i)*F (j i) = C (w i)*T i) :
    alt n F G = (∏ i ∈ range m, w i) * alt n F T := by
  let U (k i : ℕ) := if i < k then T i else G i
  have haux (k : ℕ) (hk : k ≤ m) : alt n F G = (∏ i ∈ range k, w i) * alt n F (U k) := by
    induction k with
    | zero =>
      have : U 0 = G := by funext i; simp [U]
      simp [this]
    | succ k ih =>
      have hkn : 2*k+1 < n := by omega
      have heq : U (k+1) = Function.update (U k) k (T k) := by
        funext i
        by_cases h : i=k
        · simp [h,U]
        · simp only [U,Function.update_of_ne h,show (i < k+1) = (i<k) by exact propext (by omega)]
      have ho := alt_elim F (U k) hkn (hj k (by omega)) (v k)
      rw [show U k k = G k by simp [U], he k (by omega), alt_scale_g _ _ hkn,
        ← heq] at ho
      rw [ih (by omega), ← ho,prod_range_succ,mul_assoc]
  rw [haux m le_rfl]
  have hu : alt n F (U m) = alt n F T := by
    apply alt_congr (fun _ _ => rfl)
    intro i hi
    simp [U,show i<m by omega]
  rw [hu]

lemma alt_sub (n m : ℕ) (hn : 2*m ≤ n) (hn' : n ≤ 2*m+1)
    (F G : ℕ → P) (j : ℕ → ℕ) (v : ℕ → R)
    (hj : ∀ i < m, 2*j i < n) :
    alt n F G = alt n F (fun i => G i - C (v i)*F (j i)) := by
  simpa only [prod_const_one,one_mul] using
    alt_change n m hn hn' F G (fun i => G i - C (v i)*F (j i)) j v (fun _ => 1) hj
      (by intros; simp)

end Sokal
