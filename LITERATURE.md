# Scope of the priority check

27 December 2026, UTC

## Question identified

In his [2014 Flajolet seminar](https://semflajolet.math.cnrs.fr/wp-content/uploads/2022/03/Sokal-slides-IHP.pdf#page=33) Alan Sokal defined the ordinary binomial deformation $F_n$ and its discriminant in the variable $x$. [Printed slide 33](https://semflajolet.math.cnrs.fr/wp-content/uploads/2022/03/Sokal-slides-IHP.pdf#page=34) divides by $q^{2\binom n3}(1-q)^{\binom n2}$. Conjecture 1 concerns the positivity of the coefficients of that quotient. The same slide asks for a counting interpretation. The cases $n=0,1$ have value one by convention. Sokal records computations through $n=40$ there and through $n=44$ in his [Queen Mary slides](https://www.qmul.ac.uk/maths/media/maths/research/sokal.pdf#page=35).

The degree, endpoint formulas and value at one appear in Sokal's slides. We do not claim priority for them. Our principal result is strict positivity in all degrees, with an integral monic normalization, a comparison between consecutive orders and a description by integer arrays. Sections 2, 3 and 5 give the more general ordered-pair result.

Conjecture 2 asks for strict log-concavity. [Printed slide 34](https://semflajolet.math.cnrs.fr/wp-content/uploads/2022/03/Sokal-slides-IHP.pdf#page=35) concerns Hankel minors. The [MSU talk, slide 35](https://users.math.msu.edu/group/combinatorics-graph-theory-seminar/sokal.pdf#page=185) and [Sokal's research proposal, p. 5](https://www.ucl.ac.uk/~ucahad0/sokal_EPSRC_research.pdf#page=5) discuss obstacles to proving the stronger Hankel statement. Those later references alone would not establish the status of the individual coefficients.

## Closest tools and related problems

* Diagonal rescaling of coefficient vectors has a standard $q$-Borel interpretation. Compare [T. Morita, Definition 2 and Lemma 2](https://arxiv.org/pdf/1105.1998#page=5). We use the elementary shift calculation for a full pair of Sylvester blocks. It leaves the determinant unchanged.
* A resultant against a dilation of the variable is closely connected to the quantized discriminant of [M. E. H. Ismail and N. S. Witte, Eq. (1.8)](https://arxiv.org/pdf/math/0012259#page=3). Rogers–Szegő polynomials use Gaussian binomial coefficients. The polynomial in Conjecture 1 has ordinary binomial coefficients multiplied by powers of $q$.
* [O. Holtz, S. Khrushchev and O. Kushel](https://arxiv.org/abs/1506.07379) analyze generalized Hurwitz matrices, the Euclidean algorithm and zero-free sectors. A sign at every real value of a parameter alone would be insufficient for coefficient positivity.
* The heat-polynomial results of Koide and Schubr, discussed in [LO-2026-0456](https://research.luminaryoddities.org/LO-2026-0456), concern $\exp(-t\partial_x^2/2)p$. Here the equation is $q\partial_q F_n=x^2\partial_x^2 F_n/2$. Positivity in the additive heat time does not immediately control the coefficients after the required division in $q$.
* [LO-2026-0607](https://research.luminaryoddities.org/LO-2026-0607) treats tree inversion enumerators, another sequence in the same series of talks.

## Search limits

The public searches included arXiv titles and full text, seminar material, ordinary web indexing, and indexed records on GitHub, Zenodo, Figshare, DataCite and the Luminary archive. Phrases and variants included `reduced binomial discriminant`, `Sokal coefficients Hankel`, `hyperfactorial`, `Jensen polynomials deformed exponential`, `multiplicative heat flow discriminant`, `unitary Hermite`, `quantized discriminant`, `q-Borel Sylvester`, `powers of linear forms`, `interlacing arrays` and the first small coefficient lists. Independent AI-assisted searches also investigated generalized Hurwitz matrices and interpolation methods.

We found no earlier public proof of the full coefficient assertion or of the ordered-pair theorem in these searches. Unindexed articles, inaccessible texts, private manuscripts, recent postings and formulations with different terminology could have escaped them. This is a dated search record. Formal verification establishes a theorem about the stated polynomials and says nothing about bibliographic priority.
