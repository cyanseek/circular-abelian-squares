# Exact affine counts for two odd letter multiplicities

Let $w$ be a nonconstant circular binary word with $r$ ones and $s$ zeros. In $w_{a,b}$ repeat each one $a$ times and each zero $b$ times. In a cyclic factor of length at most one circuit, suppose the two consecutive halves have the same counts of each letter. Its type is the pair $(x,y)$ counting ones and zeros **in one half**. Write $N_{a,b}$ for the number of distinct nonempty types in $w_{a,b}$ and $N=N_{1,1}$.

**Exact count.** For all positive odd $a,b$, regardless of the parity of the starting word,

$$
N_{a,b}=N+\frac{a-1}{2}(N_{3,1}-N)+\frac{b-1}{2}(N_{1,3}-N).
$$

These three measurements suffice even for very large multipliers. The formula has no product term. We also prove that the components of the bipartite incidence graph of the augmented type set correspond bijectively under the two expansions.

**Endpoint consequence.** Suppose now $r$ is odd and $s$ is even. For positive odd $a,b$,

$$
a+b\ \ge\ \min\{r+1,s+2\}
\quad\Longrightarrow\quad
N_{a,b}\ \ge\ (ar+bs-1)/2.
$$

In fact it suffices that the possible shortfall $(r+s-1)/2-N$ is at most $(a-1)/2+(b-1)/2$. Neither theorem assumes that the seed satisfies the endpoint inequality in [Bhattacharjee, Conjecture 5.5](https://hexagonmath.org/pdf/2610.00473v2#page=10). The unrestricted case remains open here.

[Schubr](https://doi.org/10.5281/zenodo.24724493) uses interval tests in Section 9, piecewise affine counting for six runs in Section 10 and an even-run argument in Section 13. Here the run count is arbitrary and the count is a single affine expression over all odd pairs of multipliers for each fixed word. The proof also gives a short discrete derivation of the even-run bound.

## The one-letter calculation

Write $P_{a,b}$ for the type set with $(0,0)$ adjoined and $P=P_{1,1}$. Use the [periodic lattice path](README.md) with unit right steps for ones and unit up steps for zeros. A type corresponds to three vertices in arithmetic progression. The step $(x,y)$ must satisfy $0\le 2x\le ar$ and $0\le 2y\le bs$. These bounds impose exactly the one-circuit cutoff for a nonnegative step.

Let $X_i$ be the first coordinate of the vertical edge starting on row $i$ in the original word. Row $i$ of $w_{a,1}$ has first coordinates in $[aX_{i-1},aX_i]$. For a progression starting on row $i$ with vertical step $y$, put $l_j=X_{i+jy-1}$ and $u_j=X_{i+jy}$ for $j=0,1,2$. The three intervals

$$
[a l_j-jx,\ a u_j-jx]\qquad (0\le j\le 2)
$$

must have a common integer point. Their endpoints are integers, so pairwise intersection is necessary and sufficient. Including the horizontal cutoff gives

$$
\begin{aligned}
\max\{0,2(l_1-u_0),2(l_2-u_1),l_2-u_0\}
&\le 2x/a,\\
2x/a &\le \min\{r,2(u_1-l_0),2(u_2-l_1),u_2-l_0\}.
\end{aligned}
$$

Both bounds are integers independent of $a$. This gives three deductions.

1. $(ax,y)\in P_{a,1}$ exactly when $(x,y)\in P$.
2. For odd $a$, if $(x,y)\in P_{a,1}$ then $(\operatorname{round}(x/a),y)\in P$. The doubled normalized coordinate is either an even integer or strictly between two consecutive integers. In the latter case the even endpoint satisfies the same bounds. The rounded column works simultaneously for every row using the original column.
3. For $x=au+d$ with $0<2d<a$, membership at $(x,y)$ is equivalent to membership of $(3u+1,y)$ in $P_{3,1}$. When $a<2d<2a$, the equivalent test uses $(3u+2,y)$. In each case the two normalized coordinates lie in the same open interval between consecutive integers.

Among the nonzero residues modulo odd $a$, each of the two cases contains exactly $(a-1)/2$ residues. Sum the contributions and subtract the zero type once to get

$$
N_{a,1}=N+\frac{a-1}{2}(N_{3,1}-N).
$$

Interchanging the letters gives the corresponding identity for $N_{1,b}$.

## Why the counts add

Every vertex $(u,v)$ of the expanded path satisfies $a\mid u$ or $b\mid v$. Indeed, it lies on an expanded vertical or horizontal edge. Among the three vertices of a progression, two have a common divisibility condition. Taking their difference shows

$$
a\mid 2x\quad\text{or}\quad b\mid 2y.
$$

For odd $a,b$ this forces $a\mid x$ or $b\mid y$. By the exact-multiple test applied in the two possible expansion orders,

$$
P_{a,b}=\{(ax,y):(x,y)\in P_{1,b}\}\ \cup\
\{(x,by):(x,y)\in P_{a,1}\}.
$$

The intersection is precisely $\{(ax,by):(x,y)\in P\}$. Both orders describe the same word, with row sequence $aX_{\lfloor i/b\rfloor}$. Counting the union yields $N_{a,b}+N=N_{1,b}+N_{a,1}$, which proves the stated formula.

**Components.** Give each possible nonnegative count of ones a vertex on the left and each possible nonnegative count of zeros a vertex on the right. The edges are the pairs of $P$, including zero. Every vertex has an edge by the two [projection bounds](README.md). Rounding both normalized coordinates maps edges back to $P$, left inverse to the lift $(x,y)\mapsto(ax,by)$. Both maps preserve adjacency of edges. Every enlarged edge shares at least one endpoint with the lift of its rounded image by the divisibility condition. Thus two enlarged edges are linked by a chain of incident edges exactly when their rounded images are linked. This proves the component claim for this graph of nonnegative counts.

Oddness is essential for additivity. For $w=01$, $N=0$ and $N_{2,1}=N_{1,2}=1$, whereas $N_{2,2}=3$. The extra type $(1,1)$ occurs in the rotation $0110$.

## Endpoint proof

Suppose every one-run has even length. All $X_i$ then have the same parity. For each $k\ge 0$ with $2(k+1)\le r$, the projection bound in $w_{2,1}$ supplies a type $(2k+1,y)$. In the interval test the normalized doubled coordinate is $2k+1$. Both bounds are even since $r$ and all differences of $X_i$ are even. The test therefore holds at $2k$ and $2k+2$ as well. This supplies $(k,y)$ and $(k+1,y)$ in $P$. Reserve the largest first coordinate for every second coordinate. In addition, the pairs $(k,y)$ just constructed are all different and none is reserved. After subtracting the zero type we obtain $N\ge\lfloor r/2\rfloor+\lfloor s/2\rfloor$. Interchanging the letters proves the bound for even zero-runs.

Assume henceforth $r$ odd and $s$ even. The [one-letter growth theorem](README.md) gives

$$
N_{a,1}-N\ \ge\ (a-1)(r+1)/2.
$$

In the other direction the projection argument always gives $N_{1,b}-N\ge (b-1)s/2$. If the seed meets the endpoint, these estimates and additivity suffice.

If the seed falls short, it cannot have every zero-run even. We claim the other direction then also gains an extra $(b-1)/2$ types. If there is an even one-run, the first construction in the [growth proof](README.md) applies with letters exchanged. If all one-runs are odd, their number is odd. The same odd number of zero-runs sums to the even integer $s$. Equal zero-run lengths would all be even, which has been excluded. Thus two zero-runs differ in length and the second construction in the growth proof applies. In either case $N_{1,b}-N\ge (b-1)(s+1)/2$.

Add the two gains using the exact identity. After subtracting the new target, the margin has increased by at least $(a-1)/2+(b-1)/2$ in the shortfall case. Finally the projection bound $N\ge\max\{\lfloor r/2\rfloor,\lfloor s/2\rfloor\}$ limits the possible original shortfall to $\min\{r-1,s\}/2$. This proves both sufficient conditions. $\square$

## Examples and checks

Each row uses direct enumeration on the expanded word in addition to the three small measurements.

| Starting word | $(a,b)$ | $(N,N_{3,1},N_{1,3})$ | Length | $N_{a,b}$ | Target | Components |
|---|---|---|---:|---:|---:|---:|
| `1011001000111011000` | $(5,5)$ | $(13,35,34)$ | 95 | 99 | 47 | 1 |
| `1110101101000111010` | $(3,7)$ | $(15,38,34)$ | 89 | 95 | 44 | 1 |
| `000000000110000111000111111` | $(5,7)$ | $(22,43,56)$ | 167 | 166 | 83 | 2 |

In the first two examples the sum of the multipliers is exactly the sufficient threshold, while the individual multipliers are below the previous single-letter threshold. The first two expanded words have ten and twelve runs respectively, with odd runs of each letter.

Disconnected examples can even have every one isolated. Take $w=\prod_{i=1}^{11}0^{g_i}1$ with

$$
(g_i)=(95,1,1,16,55,64,55,51,1,1,24).
$$

This circle has length $375$ and $370$ types. Its augmented graph has two components, separated by the equivalence $x\le4\iff y\le122$ on its edges. The three counts are $(370,410,1101)$. The formula gives $365500000002000000000000000000370$ types at $(a,b)=(10^{20}+1,10^{30}+1)$. This last number is calculated from the formula. No enumeration at those multipliers is needed.

## Reproduction

[OddScaling.lean](OddScaling.lean) imports [SparseGaps.lean](SparseGaps.lean) and thereby [OddDilation.lean](OddDilation.lean). The principal declarations under `BinaryCircle.Circle` are `one_axis`, `additive`, `both_affine`, `both_retract`, `linked_iff`, `even_runs`, `covers_deficit` and `both_endpoint`. The files print axiom dependencies. Tests used Lean 4.36.0 and Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

With the three sources together in a matching Mathlib project, run the following in their directory.

~~~sh
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
lean -j1 -DautoImplicit=false -DwarningAsError=true -o OddDilation.olean OddDilation.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o SparseGaps.olean SparseGaps.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true OddScaling.lean
python -B check_scaling.py
~~~

[check_scaling.py](check_scaling.py) imports the literal factor counter in [check.py](check.py). It tests 427 nonconstant rotation classes through length 11 and all nine pairs from $\{1,3,5\}^2$, plus the examples and even control above. The finite tests are independent of the general proofs.
