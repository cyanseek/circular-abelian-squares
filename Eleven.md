# Eleven occurrences of one letter in odd binary circles

An abelian square consists of two consecutive blocks with equal letter counts. Its type records the counts in one block. Write $N(w)$ for the number of different types across all starting positions of a circular binary word $w$, using nonempty squares that traverse at most one circuit.

**Theorem (computer-assisted).** If $|w|$ is odd and some letter occurs eleven times, then $N(w)\ge (|w|-1)/2$. There is no upper bound on the other letter count.

Together with [the row-intersection theorem](RowCuts.md), this gives the endpoint for **at most eleven** occurrences of one letter. It extends the range of [Schubr, Proposition 11.1](https://research.luminaryoddities.org/LO-2026-0325/v/1/files/Abelian_Square_Type_Prefixes.pdf#page=11), which treats at most seven. The unrestricted endpoint in [Bhattacharjee, Conjecture 5.5](https://hexagonmath.org/pdf/2610.00473v2#page=10) remains open here.

Eleven is the first count at which the row graph can be disconnected. One row can repeat several previously seen coordinates. These repeats can make up the deficit from a disconnected component. Below we use seven quantifier-free linear integer decisions to bound the number of repeats. [Eleven.lean](Eleven.lean) checks the mathematical reductions. The [query generator](check_eleven.py) and the solver decisions are external to Lean.

## Repeats in the rows

Write $r$ for the number of ones, $s$ for the number of zeros, $m=\lfloor r/2\rfloor$ and $U=\lfloor s/2\rfloor$. Include the empty type. As in [RowCuts.md](RowCuts.md), let $R_k$ consist of all possible zero counts in a half containing $k$ ones. For $1\le k\le m$ put

$$
a_k=\left|R_k\cap\bigcup_{0\le j<k}R_j\right|.
$$

Every column $0,\ldots,U$ occurs by [one-letter projection](README.md#the-projections). The first occurrence of each column accounts for $U+1$ augmented types, with each later occurrence counted once, giving

$$
N(w)=U+\sum_{k=1}^{m}a_k.
$$

There is also a bound that uses just a prefix of these counts. Join two rows if they intersect. If $d$ of the rows numbered above $q$ have no path to any of $0,\ldots,q$, then

$$
N(w)\ge U+\sum_{k=1}^q a_k + (m-q)-d .
$$

Indeed, visit rows $0,\ldots,q$ first in order, then visit later rows at finite distance from this set by increasing distance. Each such later row repeats at least one coordinate from its predecessor on a shortest path. The other rows may be listed last. This proves the bound without any connectivity hypothesis. In particular the endpoint follows when the first sum is at least $q+d$.

## The seven decisions for eleven ones

Take $r=11$, so $s$ is even and $m=5$. A constant word satisfies the claim directly. We establish

1. $a_1\ge1$ and $a_2\ge1$.
2. At most one of $a_3,a_4,a_5$ is zero.
3. If $a_1=a_2=1$, then all three of $a_3,a_4,a_5$ are positive.

If $a_1+a_2\ge3$, assertion 2 supplies at least two more repeats. In the other case assertion 3 supplies three more. Thus $\sum a_k\ge5$, which proves the theorem.

Represent the circle as $1\,0^{g_0}\cdots1\,0^{g_{10}}$ with nonnegative gaps, and use periodic subscripts. Let $P_0=0$, $P_{i+1}-P_i=g_i$. One gap is even, since eleven odd numbers cannot sum to $s$. For an even gap $2x$, its midpoint gives $x\in R_0\cap R_1$. To see the latter membership, use the square $1\,0^x\,0^x\,1$ with the two ones bordering that gap. This proves $a_1\ge1$.

Given $a_1\ge1$, the remaining claims follow by excluding the following seven possibilities.

| Query | Zero repeats in rows | At most one repeat each in rows |
|---|---|---|
| `none2` | 2 | |
| `none34` | 3, 4 | |
| `none35` | 3, 5 | |
| `none45` | 4, 5 | |
| `tight3` | 3 | 1, 2 |
| `tight4` | 4 | 1, 2 |
| `tight5` | 5 | 1, 2 |

We use the [integer intervals for each row](RowCuts.md#integer-formulation) with the same symmetry conditions and the equation $\sum_i g_i=2U$. To require zero repeats in row $k$, impose disjointness of each interval in that row from each interval of every earlier row. To require at most one repeat, introduce a single $0\le u_k\le U$ for the entire row. For each interval $[a,b]$ in row $k$ and each earlier interval $[c,d]$, require disjointness or

$$
(a\ge u_k\ \lor\ c\ge u_k)\quad\land\quad
(b\le u_k\ \lor\ d\le u_k).
$$

For a nonempty intersection these two comparisons say precisely that its only possible point is $u_k$. One coordinate shared with several earlier rows still counts once.

### Three useful consequences

The generator adds some necessary conditions to make the decisions easier to reproduce.

**1. A window off center.** If $a_{k+1}=0$, then some $2k+1$ consecutive gaps have the following property. Write $A$ for the first $k$ gaps' sum, $B$ for the central gap and $C$ for the remaining $k$ gaps' sum. Then $|A-C|>B$.

In fact some window has even sum, since summing all eleven window sums gives $(2k+1)s$, an even number. If that window had $|A-C|\le B$, its horizontal midpoint would lie in the central gap. The [midpoint argument](SparseGaps.md#a-single-window) would give a common point in rows $k,k+1$. Thus there is a window off center. This condition is included for each zero row in the three paired queries and the last two tight queries.

**2. Positive gaps in the tight case.** Suppose $a_1\le1$ and every gap is positive. Then $\max g_i-\min g_i\le2$.

To prove it, take a gap $b$ followed by a larger gap $c$ and preceded by a gap $a$. The corresponding row-one interval has lower endpoint $\lceil b/2\rceil$ and upper endpoint

$$
\min\{a+b,b+c,\lfloor(a+b+c)/2\rfloor,U\}.
$$

Since $a\ge1$ and $c\ge b+1$, the first three upper bounds are at least $b+1$. If any gap were at least $b+3$, then $\lceil b/2\rceil$ and $\lceil b/2\rceil+1$ would both be in this interval and in $R_0$. This contradicts $a_1\le1$. Apply this to a minimum gap at the end of a block of minimum gaps. A constant list satisfies the claim immediately. The resulting disjunction, some gap is zero or all gaps are within two of the maximum, is used in the last two tight queries.

**3. The last column.** For any odd $r=2m+1$ and even $s$, we have $U\in R_m$. Put $D_i=P_{i+m}-P_i$. On the cyclic index set follow the step $m+1$. No two consecutive values in this order can both exceed $U$, because

$$
D_i + D_{i+m+1} = s - g_{i+m}\le s.
$$

The step is coprime to $2m+1$, so this order is a single odd cycle. Two consecutive values must both be at most $U$. For such an $i$ we have

$$
P_{i+m}\le P_i+U\le P_{i+m+1}.
$$

Starting just after the one at horizontal position $P_i$, the word of length $|w|-1$ has equal halves in letter counts. The middle point has horizontal coordinate $P_i+U$. This proves the assertion. In fact if $h$ of the values $D_i$ exceed $U$, exactly $r-2h$ such omitted-one positions work. Each large value excludes its two incident pairs, and these pairs are disjoint as edges. The inequality test is necessary as well as sufficient for the middle vertex.

The last query therefore places $U$ in row five and excludes it from all earlier rows, since that query also imposes $a_5=0$.

### Outcome

Z3 returned **unsatisfiable** on all seven queries with unbounded nonnegative gaps. [Eleven.tsv](Eleven.tsv) records the result and SHA-256 of each emitted SMT-LIB file. This proves the three assertions and completes the computer-assisted proof. $\square$

The [stride-two consequence](CoprimeStride.md#a-second-transfer-for-isolated-ones) now holds with an excess of zeros over isolated ones of at most eleven, since the transformed word has exactly that many zeros.

## Examples

The following lists give the zero gaps after the eleven successive ones. The numeric sequence $(a_1,\ldots,a_5)$ is computed from all literal square factors.

| Gap list | Length | Repeats | $N$ | Endpoint |
|---|---:|---|---:|---:|
| $(1,1,1,1,1,1,1,1,1,1,2)$ | 23 | $(1,1,1,1,1)$ | 11 | 11 |
| $(0,4,0,0,3,0,0,0,0,0,9)$ | 27 | $(5,4,4,1,0)$ | 22 | 13 |
| $(95,1,1,16,55,64,55,51,1,1,24)$ | 375 | $(42,60,34,52,0)$ | 370 | 187 |
| $(99,0,0,99,0,0,0,0,0,0,0)$ | 209 | $(1,1,2,100,1)$ | 204 | 104 |

In the middle two examples the last row is an isolated vertex. The last example shows why the tight case need only force positive later counts. It allows strong variation among those counts.

## Reproduction and trust boundary

[Eleven.lean](Eleven.lean) retains the horizontal-first convention of [RowCuts.lean](RowCuts.lean), so its parameters are the zero count followed by the one count. It proves the repeat identity, the partial bound via distance, the equivalences for zero or at most one repeat, and the implications used to prune the queries. The theorem `eleven_endpoint` takes the externally established inequalities as hypotheses. The auxiliary `last_type` verifies existence of the final type. The exact count of omitted positions given above is also checked on the finite examples.

Use Lean 4.36.0 with Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). From this directory with that Mathlib environment available, run

~~~sh
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
lean -j1 -DautoImplicit=false -DwarningAsError=true -o OddDilation.olean OddDilation.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o SparseGaps.olean SparseGaps.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o RowCuts.olean RowCuts.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true Eleven.lean
python -B check_eleven.py
~~~

All thirteen declarations reported by the last Lean module use only propositional extensionality, classical choice and quotient soundness. The direct factor check covers all 8,054 rotation classes of eleven gaps from $\{0,1,2\}$ giving odd length, plus 7,164 ordered lists of binary gaps with other lengths and the four explicit examples. It checks the exact repeat identity, the general bound at every prefix, and the predicted positions of all longest squares obtained by omitting one occurrence of the letter $1$ whenever the one count is odd. These finite checks test the implementation. The all-length theorem uses the unbounded queries.

For the integer decisions install `z3-solver==5.5.0.0` in Python 3.10 or later. The builder reuses the interval variables from `check_rows.py`. The first command reproduces all seven decisions and emits the files in the [manifest](Eleven.tsv). The second command emits the formulas alone.

~~~sh
python -B check_eleven.py --skip-literal --solver z3 --dump queries
python -B check_eleven.py --skip-literal --dump queries
~~~

Use `--only tight5` to select one query. The solver must return unsatisfiable for every selected query. Neither the query generator nor the solver decisions are certified by the Lean kernel.
