# Positivity of the reduced binomial discriminant

[Six-page paper](positivity.pdf) · [TeX](positivity.tex) · [Lean statements](SokalProof.lean) · [Verification record](verification.txt) · [Literature and priority](LITERATURE.md)

This research draft gives a proof of [Sokal's Conjecture 1, printed slide 33](https://semflajolet.math.cnrs.fr/wp-content/uploads/2022/03/Sokal-slides-IHP.pdf#page=34) from his 2014 Flajolet seminar. The work is AI-assisted and has not undergone external peer review. The dated literature search found no previous proof of the same assertion. Priority remains subject to further review.

## Result

For $n\ge2$, put

$$
F_n(x,q)=\sum_{j=0}^{n}\binom nj q^{\binom j2} x^j,\qquad
J_n(q)=\frac{\operatorname{disc}_x F_n(x,q)}{q^{2\binom n3}(1-q)^{\binom n2}} .
$$

Every coefficient of $J_n$ from degree zero through $\binom n3$ is strictly positive. In fact $P_d=J_{d+1}/(d+1)^{d+1}$ is monic with integer coefficients. Thus the greatest common divisor of the coefficients of $J_n$ is exactly $n^n$. For $d\ge2$,

$$
P_d(q) \succeq (1+q^{\binom d2})P_{d-1}(q),
$$

where $\succeq$ denotes coefficientwise comparison. The cases $J_0=J_1=1$ are immediate.

The main idea is to rescale a Sylvester matrix into pairs of shifted powers of linear polynomials. Interpolating one linear factor at a time gives a determinant recursion with nonnegative weights. At the two extremes the recursion contains two shifted copies of the preceding polynomial. For example $P_3=36+44q+21q^2+6q^3+q^4$.

The last section of the paper gives a second proof using a graph of integer arrays. It also determines the entire support and both endpoint coefficients for ordered column pairs with independently varying exponents. Conjecture 2 on log-concavity and the higher Hankel conjectures are outside the scope of this repository.

## Formal proof

| Statement | File | Content |
|---|---|---|
| `Sokal.conjecture_one` | [SokalProof.lean](SokalProof.lean) | The full sum defining $F_n$, mathlib's `Polynomial.discr`, the factorization of the discriminant, exact degree and strict positivity for every $n\ge2$ |
| `Sokal.positive_integral` and `Sokal.exact_content` | [SokalProof.lean](SokalProof.lean) | Integral monic normalization and all common coefficient divisors |
| `Sokal.discr_eq_D` | [Sylvester.lean](Sylvester.lean) | Conversion from the discriminant to the paired determinant, including the sign of the interleaving |
| `Sokal.odd` and `Sokal.ordered_pairs` | [Odd.lean](Odd.lean), [Pairs.lean](Pairs.lean) | Divisibility by the required power of $1-q$ and coefficientwise nonnegativity |
| `Sokal.red_step` | [Reduced.lean](Reduced.lean) | Coefficientwise comparison |
| `Sokal.full_step` | [Intervals.lean](Intervals.lean) | Overlap of the positive intervals |

The polynomial identity is in $\mathbb Z[q]$. There is no hypothesis about dividing by a nonzero value of $q$ or $1-q$. The degree proof uses permutation bounds, including uniqueness of a possible maximal term. For $d=1,2,3,4$, a [triangular matrix certificate](Certificate.lean) in each `Small` file proves the exact determinant and coefficient table in the polynomial ring. The array proof in Section 5, the full support theorem for general ordered pairs and the evaluation at one are written arguments outside this formalization.

## Reproduction


Use Lean 4.36.0 and the following mathlib revision. With Git, elan and the toolchain available, run from this directory on Linux.

```bash
git clone https://github.com/leanprover-community/mathlib4.git mathlib
git -C mathlib checkout fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(cd mathlib && lake exe cache get)
bash verify.sh "$PWD/mathlib"
```

The script also accepts a Lean project containing that checkout under `.lake/packages/mathlib`. Optional replay uses a built [Lean4Lean checkout](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436), `leanexport` (format 3.1.0), `leanchecker` and `nanoda_bin` 0.4.17 on the search path.

```bash
LEAN4LEAN_DIR="$PWD/lean4lean" EXPORT=1 bash verify.sh "$PWD/mathlib"
```


The optional export checks the complete dependencies of the listed theorems. [nanoda.json](nanoda.json) permits only propositional extensionality, classical choice and the quotient soundness axiom. The verification script retains its temporary directory and prints its path.

The separate exact arithmetic check needs Python 3.11 and the standard library.

```bash
python3 -B checks.py
sha256sum -c SHA256SUMS
```

It reconstructs $P_d$ directly from discriminants through $n=12$, compares the paired determinants and the lower bound, and checks the array counting recurrence coefficient by coefficient through $n=6$. It traverses the entire array graph through $d=4$, compares 75 ordered-pair examples with direct determinants at four integer values each, and tests four zero cases. The PDF can be rebuilt with `tectonic positivity.tex`.
