# Isolated letters and the excess of the other letter

Consider a binary circular word in which every one is isolated. Let $r>0$ count its ones and $r+t$ its zeros, with $t>0$. Its length is $2r+t$. Pair each one with the zero immediately following it. Between the successive unpaired zeros there are $d_0,\ldots,d_{t-1}$ pairs, so the circle is a rotation of

$$
\prod_{i=0}^{t-1}(10)^{d_i}0,\qquad d_i\ge0,\qquad \sum_i d_i=r.
$$

Let $N$ count the distinct pairs of letter counts in one half of a nonempty abelian square, over factors of length at most one circuit. We ask when $N\ge (2r+t-1)/2$ for $t$ odd, the endpoint in [Bhattacharjee's Conjecture 5.5](https://hexagonmath.org/pdf/2610.00473v2#page=10).

**Theorem.** For positive odd $t$ the endpoint holds under either of the following conditions.

* The numbers $d_i$ are all even or all odd.
* $t\le5$, with no parity conditions on the $d_i$.

Neither condition bounds $r$ or the number of runs. In the second condition the quantity being bounded is the difference of the two letter counts. [Schubr](https://doi.org/10.5281/zenodo.24724493) treats small minority content in Section 7 and inserts an even number of copies of the other letter in Section 8. Here each one has a single partner and the minority content may be arbitrarily large.

**Quantitative bound.** Extend $d_i$ periodically and take $X_0=0$, $X_{i+1}=X_i+d_i$. For each $1\le 2j<t$ define $K_j$ to consist of the integers $k$ for which some $i$ satisfies

$$
X_{i+2j}=X_i+2k,\qquad
X_{i+j-1}\le X_i+k\le X_{i+j+1}.
$$

For any positive $t$, even or odd,

$$
N\ \ge\ r+\sum_{1\le 2j<t}|K_j|.
$$

For odd $t$ it suffices that the sum reach $\lfloor t/2\rfloor$. Multiple witnesses at one level can cover a missing level. The estimate is sharp for some words and may fall short of the conjectured endpoint for others.

## Two types per strict row

Count zeros horizontally and ones vertically. A pair $(u,k)$ now records $u$ zeros and $k$ ones per half. Adjoin $(0,0)$ for the duration of the proof. In the [staircase model](README.md) a type is a progression of three vertices with this step, subject to $0\le2u\le r+t$ and $0\le2k\le r$. Row $i$ contains all integer points with horizontal coordinate in $[A_{i-1},A_i]$, where $A_{i+r}=A_i+r+t$. Every row has width at least one, and at least one row has width at least two since $t>0$.

We claim that for every $k\ge0$ with $2k<r$ the row of types with second coordinate $k$ contains **two consecutive first coordinates**. For $k=0$ use $0,1$. For $k>0$ put

$$
D_i=A_{i+k}-A_i,\qquad F_i=D_{i+k}-D_i.
$$

If $F$ is not identically zero, it takes both signs since it sums to zero over a period. Choose $i$ with $F_{i-1}<0\le F_i$. Put $c=A_{i+k}$.

If $F_i>0$, use $c$ for the middle coordinate. The initial coordinate can be any integer in

$$
[\max(A_{i-1},2c-A_{i+2k}),\ \min(A_i,2c-A_{i+2k-1})].
$$

The left bound is strictly below the right. The row widths are positive, $A_i+A_{i+2k}>2c$ and $A_{i-1}+A_{i+2k-1}<2A_{i+k-1}\le2c$. Two consecutive choices give the claim.

If $F_i=0$, the three right endpoints form a progression. The two outer row widths sum to more than twice the middle width because $F_{i-1}<0$. One outer width is therefore at least two. Move that endpoint two units left and the middle one unit left. This changes the first coordinate of the step by exactly one. If $F$ vanishes identically, start at a row of width at least two and use the same move. Every progression constructed here satisfies the horizontal cutoff automatically, since the last row precedes the translate of the first row by one period.

Reserve the smallest entry on every row $0\le2k\le r$. Each such row exists by the [projection argument](README.md), including the equality case. On every strict row $2k<r$ reserve the largest entry too. These choices reserve $r+1$ different pairs in the augmented set.

## Additional pairs from the compressed word

Compress each $10$ to a single one, and retain the $t$ unpaired zeros. In this auxiliary word count ones horizontally and zeros vertically. Up to an origin shift its vertical edges have first coordinates $X_i$. Denote by $Y_x$ the least $i$ for which $x<X_i$. Expanding back and returning to the original coordinate order gives $A_x=Y_x+x$, since there are $x$ additional zeros before the indexed one. Thus

$$
(x+i,x)\text{ is a vertex}\quad\Longleftrightarrow\quad
X_{i-1}\le x\le X_{i+1}.
$$

Indeed $A_{x-1}\le x+i\le A_x$ is equivalent to $Y_{x-1}\le i+1$ and $Y_x\ge i$.

Fix $k\in K_j$ and a witnessing $i$. Write $a=X_i$ and $b=X_{i+2j}=a+2k$. For $\delta=-1,0,1$ the three vertices

$$
(a+i-\delta,a),\quad
(a+k+i+j,a+k),\quad
(b+i+2j+\delta,b)
$$

form a progression of step $(k+j+\delta,k)$. The vertex test at the endpoints uses monotonicity of $X$, and the middle test is precisely the condition defining $K_j$.

Here $2k\le r$ since $2j<t$. The steps for $\delta=-1,0$ satisfy both cutoffs. For $2k<r$, the step with $\delta=1$ also fits because $2k+2j+2\le r+t$. Hence $(k+j,k)$ is unreserved even when $2k=r$, where only the minimum was reserved. Different $(j,k)$ give different pairs. Adding them to the reserved pairs and subtracting the zero type proves the quantitative bound.

## Two ways to meet the endpoint

**Common parity.** For fixed $j$ consider $G_i=X_i+X_{i+2j}-2X_{i+j}$. Its sum over a period is zero by telescoping differences of $X_{i+j}-X_i$. Choose $i$ with $G_i\ge0\ge G_{i+1}$. Monotonicity gives

$$
2X_{i+j}\le X_i+X_{i+2j}
\le X_{i+1}+X_{i+2j+1}\le2X_{i+j+1}.
$$

The difference $X_{i+2j}-X_i$ is the sum of $2j$ gaps of a common parity, hence even. Its half belongs to $K_j$. This works for all $\lfloor t/2\rfloor$ levels when $t$ is odd.

**At most five excess zeros.** For $t=1$ the reserved pairs suffice. For odd $t\ge3$, $K_1$ contains the halves of all even sums of adjacent gaps. There is at least one, since parities cannot alternate around an odd cycle. This settles $t=3$.

Take $t=5$. If two distinct even sums of adjacent gaps occur, $|K_1|\ge2$ suffices. Otherwise every such sum has a common value $z$. Rotate the five gaps to $(a,b,c,d,e)$ with $a$ largest. A block of four gaps contributes to $K_2$ if its sum is even and neither outer gap exceeds half the sum.

* The blocks $(d,e,a,b)$ and $(e,a,b,c)$ have the largest gap in the middle. Either works if its sum is even.
* If both sums are odd, $c,d$ have the same parity, so $c+d=z$. If $a+b$ is even then $a+b=c+d=z$, giving the block $(a,b,c,d)$. If $e+a$ is even then $c+d=e+a=z$, giving $(c,d,e,a)$.
* Otherwise $a+b$ and $e+a$ are both odd. The odd sum of $(d,e,a,b)$ implies that $d$ has the parity of $e$, hence $b,c,d,e$ all have the same parity. Then $b+c=d+e=z$, giving $(b,c,d,e)$.

Thus $K_2$ contributes whenever $K_1$ has only one value. This finishes the proof. $\square$

## Direct checks and limitations

[check_isolated.py](check_isolated.py) reads factors in the doubled word and computes the sets $K_j$ separately. The table gives the quantitative lower bound and the direct count.

| Gap list $d$ | Length | Bound | Actual $N$ | Endpoint |
|---|---:|---:|---:|---:|
| $(9,1,5,1,1,1,1,1,21)$ | 91 | 52 | 85 | 45 |
| $(2,2,2,0,10,0,2,2,18)$ | 85 | 51 | 75 | 42 |
| $(10,2,1,1,6)$ | 45 | 23 | 32 | 22 |
| $(92,1,13,18,3,11,3)$ | 289 | 143 | 263 | 144 |

Each example has more than seven ones and contains both $101$ and $00$. None satisfies Schubr's height condition $p\ge3e-1$ or the [earlier local balance condition](SparseGaps.md) for the zeros between successive ones. The third example has $K_1=\{1,6,8\}$ and $K_2$ empty. The last has $K_1=\{7\}$, $K_2$ empty and $K_3=\{69\}$. It shows why the certificate sum alone leaves a gap in the general problem. The conjectured endpoint holds in this example by direct enumeration.

For equality take $(100)^5$, with seven nonempty types. The positive excess hypothesis in the two-type argument matters. The alternating circle $(10)^3$ has just one nonempty type.

## Reproduction

[IsolatedLetters.lean](IsolatedLetters.lean) imports [SparseGaps.lean](SparseGaps.lean) and thereby [OddDilation.lean](OddDilation.lean). Under `BinaryCircle.Circle`, the main results are `two_in_row`, `isolated_lower`, `certificate_bound`, `partner_endpoint`, `parity_endpoint` and `five_endpoint`. The compressed word is encoded by its row coordinates. The operation `partner` inserts the paired zeros and interchanges the axes.

With these sources together in a Lean 4.36.0 project using Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), run the following from their directory.

~~~sh
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
lean -j1 -DautoImplicit=false -DwarningAsError=true -o OddDilation.olean OddDilation.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o SparseGaps.olean SparseGaps.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true IsolatedLetters.lean
python -B check_isolated.py
~~~

The Lean file prints the axiom dependencies. The literal tests use [check.py](check.py) and cover all 29,514 vectors of one to nine gaps in $\{0,1,2\}$ with positive sum, plus the displayed examples. The proofs require no finite search.
