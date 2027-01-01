# Abelian-square types on binary circles

**[Up to twelve occurrences of one letter](Twelve.md).** On any odd binary circle of length $n$, if either letter occurs at most twelve times, at least $(n-1)/2$ nonempty types occur. There is no restriction on the other count. This extends [Schubr, Proposition 11.1](https://research.luminaryoddities.org/LO-2026-0325/v/1/files/Abelian_Square_Type_Prefixes.pdf#page=11) from seven to twelve. [Connecting rows](RowCuts.md) suffices through ten. At eleven, rows can disconnect. [Counting repeated coordinates](Eleven.md#repeats-in-the-rows) still gives the required bound. At twelve, the last row shares a coordinate with an earlier row and [a parity constraint](Twelve.md#parity-restrictions-on-the-integer-queries) controls the rest.

The reductions use Lean. The 44 unbounded integer decisions use external solvers.

| Occurrences | Lean reduction | External decisions | Reproduce |
|---|---|---|---|
| Through ten | [RowCuts](RowCuts.lean) | [30](RowCuts.tsv) | [check_rows.py](check_rows.py) |
| Eleven | [Eleven](Eleven.lean) | [7](Eleven.tsv) | [check_eleven.py](check_eleven.py) |
| Twelve | [Twelve](Twelve.lean) | [7](Twelve.tsv) | [check_twelve.py](check_twelve.py) |

**[A terminal-row theorem](Terminal.md).** For odd length and a positive even number of ones, the last row repeats a zero count from some earlier row. The closest such row may be almost the full height away. An [infinite family](Terminal.md#a-family-with-a-strict-margin) with both letter counts unbounded beats the endpoint by at least one. The [Lean proofs](Terminal.lean) need no external solver results. A [literal factor scan](check_terminal.py) tests the constructions and boundary cases.

[Coprime strides](CoprimeStride.md) preserve the total count when the block counts differ by at most one. The [Lean proof](CoprimeStride.lean) works for even and odd lengths. It also gives a transfer for isolated letters. The number of types at a particular half-length can change.

[Isolated letters](IsolatedLetters.md) give another family satisfying the conjectured endpoint. If one letter is isolated and the other occurs $t$ more times, it suffices that $t$ is 1, 3 or 5. A parity criterion also works for arbitrarily large positive odd $t$. The [proof in Lean](IsolatedLetters.lean) uses no finite search.

[Exact counts for two odd multipliers](OddScaling.md) now give every such count from just three measurements of the initial word. The [Lean file](OddScaling.lean) also proves invariance of the connected components of the type graph.

A [second paper](SparseGaps.md) proves the conjectured endpoint for sparse zeros and for a separate local balance condition. The [Lean proof](SparseGaps.lean) uses the same model and projection lemma.

## A sharp growth bound under odd dilations

Let $w$ be a binary circular word with $r$ ones and $s$ zeros. A factor may wrap around the circle and has length at most $r+s$. An abelian square has two consecutive halves with equal letter counts. Its **type** is the pair $(x,y)$ counting ones and zeros in one half. Write $N(w)$ for the number of distinct nonempty types. Let $D_a w$ replace each one by $a$ consecutive ones and leave the zeros unchanged.

**Theorem.** Suppose $r$ is odd and $s$ is positive and even. For every positive odd integer $a$,

$$
2N(D_a w) \ \ge\ 2N(w) + (a-1)(r+1).
$$

The coefficient is sharp. For example, $w=0110111$ and $a=5$ give $N(w)=3$ and $N(D_5 w)=15$. In particular,

$$
a \ge \min\{r,s+1\}
\quad\Longrightarrow\quad
N(D_a w) \ \ge\ \frac{ar+s-1}{2}.
$$

This proves the endpoint of [Bhattacharjee's Conjecture 5.5](https://hexagonmath.org/pdf/2610.00473v2#page=10) on an unbounded family with arbitrarily many runs. The conclusion requires no endpoint inequality for the starting word. It also shows that the margin above the conjectured bound increases by at least $(a-1)/2$, even below this threshold.

[Schubr](https://doi.org/10.5281/zenodo.24724493) refuted the stronger assertion about every cutoff on half-lengths. He proved the endpoint for several families including words with all runs of one letter even. His Section 8 expands the word by inserting an even number of copies of the other letter after each occurrence of a chosen letter. Here we repeat the **same** letter. The argument below locates fresh columns in which both a pure and a mixed type must occur. The unrestricted endpoint remains open in this work.

## Proof

Include $(0,0)$ temporarily. Read the periodic word as a lattice path with a right step for a one and an up step for a zero. The integer vertices in row $j$ have first coordinates in $[X_{j-1},X_j]$, where $X_j$ is the position of the vertical edge from row $j$ to row $j+1$. Then $X$ is nondecreasing and $X_{j+s}=X_j+r$. Conversely these data specify the word, with $X_j-X_{j-1}$ ones before the $j$-th zero.

A pair $(x,y)$ belongs to the augmented type set precisely when

$$
0\le 2x\le r,\qquad 0\le 2y\le s
$$

and the path contains three vertices in arithmetic progression with step $(x,y)$. Indeed, time along the path is the sum of the coordinates. A factor using at most one circuit cannot use more than the available count of either letter. Conversely the two displayed bounds imply the length bound.

### The projections

We give the column argument, following [Bhattacharjee, Lemma 2.5](https://hexagonmath.org/2610.00473v2), including the case at an exact half-period. Every integer $y$ with $0\le 2y\le s$ occurs as the second coordinate of some augmented type. The case $y=0$ is immediate. For $y>0$, put

$$
D_i=X_{i+y}-X_i,\qquad F_i=D_{i+y}-D_i.
$$

The sequence $D$ is periodic. At a minimum $j$ we have $F_{j-y}\le 0\le F_j$. There is therefore an index $i$ with $F_{i-1}\le 0\le F_i$. Put $c=X_{i+y}$. These inequalities imply

$$
X_{i-1}+X_{i+2y-1}\le 2X_{i+y-1}\le 2c
\le X_i+X_{i+2y}.
$$

Choose endpoint coordinates in the intervals for rows $i$ and $i+2y$ summing to $2c$. This is possible over the integers since each is a full integer interval. The resulting horizontal step $x$ is nonnegative. The row order gives $x\le r$ and, if $2y<s$, gives $2x\le r$. In the remaining case $2y=s$, a step with $2x>r$ can be replaced by $(r-x,s-y)=(r-x,y)$. Reverse the progression and add one period to the new middle vertex and two to the new last vertex.

Interchanging the letters proves the other projection, so that

$$
N(w)\ \ge\ \max\{\lfloor r/2\rfloor,\lfloor s/2\rfloor\}.
$$

### New columns

In $D_a w$ the row coordinates are $aX_j$. Every old type $(x,y)$ survives as $(ax,y)$. Every integer $x$ between $0$ and $\lfloor ar/2\rfloor$ occurs in the new first projection. Exactly $\lfloor ar/2\rfloor-\lfloor r/2\rfloor$ of these column indices are not divisible by $a$. This supplies as many new types.

We claim that there is some integer $t\ge 0$ for which every integer $x$ in

$$
at<2x<a(t+1)
$$

gives **both** a pure type $(x,0)$ and a type $(x,y)$ with $y>0$. Such an $x$ is never divisible by $a$. When $a$ is odd, this open interval for $2x$ contains exactly $(a-1)/2$ even integers.

First suppose some zero-run has even length $b$. Take $t=0$. For $0<2x<a$ the pure type fits into any stretched one-run. Take $x$ ones before the zero-run, all $b$ zeros, and $x$ ones after it. This gives $(x,b/2)$.

Otherwise every zero-run is odd. Their number is even since $s$ is even. There are equally many one-runs, and because $r$ is odd these cannot all have the same length. Pick a one-run of length $h$ shorter than another one of length at least $h+1$. Take $t=h$. The longer run supplies $(x,0)$. Let $b,d$ be the zero-run lengths immediately before and after the shorter run and let $y=\min(b,d)$. Put $z=2x-ah$, so $0<z<a$. If $b\le d$, take the last $z$ ones before the left zero-run, its $b$ zeros, the entire stretched $ah$ ones, and $b$ zeros on the right. The midpoint lies in the $ah$ ones because $z<x<ah$. The two halves each have $x$ ones and $b$ zeros. If $d<b$, use the reflected construction. The two neighboring zero-runs are distinct, so the factor fits in one circuit.

Adding the second type in each of these fresh columns gives

$$
N(D_a w) \ge N(w)+
\lfloor ar/2\rfloor-\lfloor r/2\rfloor+\lfloor(a-1)/2\rfloor .
$$

This inequality holds for positive even $a$ as well, by counting the even integers in the same open interval. For odd $a$ it gives the first claim. The projection bound on $w$ gives

$$
2N(D_a w)-(ar+s-1)
\ \ge\ a-1-\min\{r-1,s\}.
$$

This proves the endpoint under the stated condition. $\square$

## Scope and checks

The runs in each example are specified as consecutive pairs of lengths of ones and zeros **before** dilation.

| Run pairs | $a$ | Final length | $N(w)$ | Growth bound on $N(D_a w)$ | Actual $N(D_a w)$ | Endpoint target |
|---|---:|---:|---:|---:|---:|---:|
| $(1,1),(2,2),(1,3),(3,1),(2,3)$ | 9 | 91 | 13 | 53 | 101 | 45 |
| $(3,1),(1,1),(2,1),(1,3),(3,1),(1,1)$ | 9 | 107 | 15 | 63 | 107 | 53 |

Both outputs have more than six runs, more than seven copies of each letter, and odd runs of each letter. Each has adjacent identical symbols of both kinds, so the uniform insertion reduction in Schubr's Section 8 cannot start. The height criterion $p\ge 3e-1$ from his Theorem 5.2 also fails. The respective $(p,e)$ values are $(91,279)$ and $(107,218)$.

The parity orientation matters. For $w=011$ and $a=3$, the gain is $2$ whereas the strict formula would require $3$. The proof also avoids an obstruction to extending the connectivity argument of Schubr's Section 13. For $000000000110000111000111111$, form the bipartite graph on residues modulo $11$ and $16$ with an edge for zero and both signs of every type. The component with first residues $\{5,6\}$ and second residues $\{7,8,9\}$ is proper. This word has 22 types and easily satisfies the required 13.

## Reproduction

[OddDilation.lean](OddDilation.lean) formalizes the staircase encoding, the half-length criterion, both projections, the growth bound and its endpoint consequence. The integer row sequence directly encodes the gaps before successive zeros. The file has no hypotheses about the number or distribution of runs.

Use Lean 4.36.0 with Mathlib at [fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). From a matching Mathlib project, point the final argument at this file.

~~~sh
lake env lean -j1 -DautoImplicit=false -DwarningAsError=true OddDilation.lean
~~~

The final declarations are `BinaryCircle.Circle.odd_growth` and `BinaryCircle.Circle.endpoint`. The file prints the axioms of both. They use only propositional extensionality, classical choice and quotient soundness.

[check.py](check.py) uses direct comparisons of letter counts on the doubled word. It covers every nonconstant rotation class through length 14 at five multipliers, the two worked examples, the sharpness example and the two controls.

~~~sh
python -B check.py
~~~

## References

1. Deep Bhattacharjee, [The minimum number of distinct abelian squares in a binary circular word](https://hexagonmath.org/2610.00473v2), version 2, 22 October 2026. See Lemma 2.5 and Conjecture 5.5.
2. Scott Schubr, [The first failing prefix for abelian-square types in odd circular words](https://research.luminaryoddities.org/LO-2026-0325/v/1), edition 1, 1 December 2026. [DOI 10.5281/zenodo.24724493](https://doi.org/10.5281/zenodo.24724493).

The proof, Lean file and computations were developed with OpenAI Codex. No external review is claimed.
