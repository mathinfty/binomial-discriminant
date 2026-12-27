import Small1
import Small2
import Small3
import Small4
import Intervals
import Sylvester

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

theorem red_positive (d : ℕ) (hd : 0 < d) : Full d := by
  by_cases h : 4 ≤ d
  · induction d, h using Nat.le_induction with
    | base => exact pos_4
    | succ d h ih => exact full_step d h (ih (by omega))
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl|rfl|rfl
  · exact pos_1
  · exact pos_2
  · exact pos_3

/-- Stronger normalized form: the factor after nⁿ is monic, integral,
and strictly positive on the full range of degrees. -/
theorem positive_integral (n : ℕ) (hn : 2 ≤ n) :
    ∃ p : ℤ[X], (F n).discr =
        (n : ℤ[X])^n * q^(2*n.choose 3) * (1-q)^(n.choose 2) * p ∧
      p.natDegree = n.choose 3 ∧ p.Monic ∧ (∀ i ≤ n.choose 3, 0 < p.coeff i) := by
  obtain _|d := n
  · omega
  have hp := red_positive d (by omega)
  have md := red_monic_of_pos d (hp _ le_rfl)
  refine ⟨red d, ?_, md.1, md.2, hp⟩
  rw [discr_eq_D, D_factor, common, tri, cone]
  ring

/-- Sokal's reduced discriminant in the original normalization. The identity
is in ℤ[q]; no division convention at q = 0 or q = 1 is required. -/
theorem conjecture_one (n : ℕ) (hn : 2 ≤ n) :
    ∃ J : ℤ[X],
      (∑ k ∈ range (n+1), C ((n.choose k : ℤ[X]) *
        (X : ℤ[X])^(k.choose 2)) * X^k).discr =
        (X : ℤ[X])^(2*n.choose 3) * (1-X)^(n.choose 2) * J ∧
      J.natDegree = n.choose 3 ∧ (∀ k ≤ n.choose 3, 0 < J.coeff k) := by
  obtain ⟨p,he,hd,_,hp⟩ := positive_integral n hn
  have h : ∀ k ≤ n.choose 3, 0 < ((↑(n^n : ℕ) : R) * p).coeff k := by
    intro k hk
    rw [coeff_natCast_mul]
    exact mul_pos (by exact_mod_cast Nat.pow_pos (show 0 < n by omega)) (hp k hk)
  refine ⟨(↑(n^n : ℕ) : R) * p, ?_, ?_, h⟩
  · change (F n).discr = q^(2*n.choose 3) * (1-q)^(n.choose 2) * _
    rw [he, Nat.cast_pow]
    ring
  · apply natDegree_eq_of_le_of_coeff_ne_zero _ (h _ le_rfl).ne'
    refine natDegree_mul_le.trans ?_
    rw [natDegree_natCast, hd, zero_add]

/-- Integer divisors common to the coefficients of the original Jₙ. -/
theorem exact_content (d : ℕ) (hd : 0 < d) (c : ℤ) :
    (∀ i, c ∣ ((↑((d+1)^(d+1) : ℕ) : R) * red d).coeff i) ↔
    c ∣ (↑((d+1)^(d+1) : ℕ) : ℤ) := by
  simp only [coeff_natCast_mul]
  refine ⟨fun h => ?_, fun h i => dvd_mul_of_dvd_left h _⟩
  have ht := h (red d).natDegree
  have hm := (red_monic_of_pos d (red_positive d hd _ le_rfl)).2
  rwa [coeff_natDegree, hm.leadingCoeff, mul_one] at ht

end Sokal
