# Twelve occurrences and the parity of centered windows

**Theorem (computer-assisted).** Let $w$ be a circular binary word of odd length with exactly twelve ones. The number $N(w)$ of distinct abelian-square types satisfies

$$
N(w)\ge (|w|-1)/2.
$$

A type records the two letter counts in one half of a nonempty factor whose two halves have equal counts. The factor may wrap around the circle and has length at most $|w|$. There is no upper bound on the zero count.

Together with [the bound through ten occurrences](RowCuts.md) and [the eleven-occurrence theorem](Eleven.md), the result proves the endpoint of [Bhattacharjee's Conjecture 5.5](https://hexagonmath.org/pdf/2610.00473v2#page=10) whenever some letter occurs at most twelve times. [Schubr, Proposition 11.1](https://research.luminaryoddities.org/LO-2026-0325/v/1/files/Abelian_Square_Type_Prefixes.pdf#page=11) gives the earlier bound of seven. The general endpoint remains open here.

The proof uses the [terminal-row theorem and walks of centered windows](Terminal.md). These give the entire last-row contribution and restrictions on the earlier rows. Seven remaining decisions are performed in unbounded linear integer arithmetic.

## Counting

Let $s$ be the odd number of zeros, $U=(s-1)/2$, and write the circle as the cyclic concatenation of the blocks $1\,0^{g_i}$, with the $g_i$ nonnegative. Take indices modulo twelve. Let $R_j$ contain the possible zero counts in a half with $j$ ones, including the empty type in row zero. Define

$$
a_j=\left|R_j\cap\bigcup_{0\le k<j}R_k\right|.
$$

By the [repeat identity](Eleven.md#repeats-in-the-rows),

$$
N(w)=U+a_1+a_2+a_3+a_4+a_5+a_6.
$$

At least one gap is even, giving $a_1\ge1$. The [terminal-row theorem](Terminal.md) proves $a_6\ge1$. We check the following seven assertions.

| Cases | Assertion | Number of queries |
|---|---|---:|
| `none2` | $a_2\ge1$ | 1 |
| `none34`, `none35`, `none45` | $a_i+a_j\ge1$ for $3\le i<j\le5$ | 3 |
| `tight3`, `tight4`, `tight5` | If $a_1,a_2\le1$ then $a_j\ge1$ for $3\le j\le5$ | 3 |

If $a_1+a_2\ge3$, at least two of $a_3,a_4,a_5$ are positive. If $a_1+a_2=2$, all three are positive. In either case the first five terms sum to at least five. Adding the terminal term gives $N(w)\ge U+6=(|w|-1)/2$.

## Parity restrictions on the integer queries

Use the same [interval construction](RowCuts.md#integer-formulation) with twelve gaps summing to $2U+1$, and the [zero and singleton tests](Eleven.md#the-seven-decisions-for-eleven-ones) to assert the negation of each claim. A largest gap is rotated to index zero and reflection gives $g_1\ge g_{11}$. As before, the two larger tight queries also use the necessary condition that some gap is zero or all gaps are within two of the maximum. This follows from $a_1\le1$ by the argument in [Eleven.md](Eleven.md#three-useful-consequences), which uses no special number of gaps.

Set $P_0=0$, $P_{i+1}-P_i=g_i$, $P_{i+12}=P_i+s$. A width $b=2j-1$ at index $i$ is centered if

$$
2P_{i+j-1}\le P_i+P_{i+b}\le 2P_{i+j}.
$$

If $a_j=0$, every such centered window must have odd gap sum. Otherwise the midpoint gives a common type coordinate in rows $j-1,j$. Equivalently the two-color function

$$
c_i=(P_i-i)\bmod 2
$$

has $c_{i+b}=c_i$ on all centered windows of this width. But $c_{i+12}=1-c_i$, since the zero count is odd. This gives three useful tests.

**Orbits of a single width.** For any fixed width $b$, put $d=\gcd(b,12)$. Starting anywhere and taking $12/d$ steps of size $b$ winds around the twelve indices $b/d$ times, an odd number. If $a_j=0$, at least one edge in each orbit must be off center. The orbits are precisely the residue classes modulo $d$. For $j=2,5$ this gives a constraint in each of three classes. For $j=3,4$ it gives one constraint. The three tight queries use just the weaker condition that there is some window off center.

**Complementary widths.** In `none34`, a centered step of width five at $i$ and a centered step of width seven at $i+5$ would preserve the color over twelve indices. For each $i$, at least one of the two must be off center.

**The double cover.** In `none45`, put a Boolean color on each of the twelve residues and fix $c_0=0$. For the widths seven and nine, require equal colors across every centered step that stays within the chosen period and opposite colors across a centered step that wraps. Any separating word provides these Booleans via the displayed parity formula. The program only imposes these implications, leaving the colors otherwise free.

All these restrictions are consequences of the proposed failures. The orbit argument also works with any positive number $r$ of ones when $r+s$ is odd. In that case $d=\gcd(b,r)$ and $c_{i+r}=1-c_i$. This allows a residue-class test even for window lengths that do not divide the period.

**Outcome.** Z3 returned unsatisfiable on all seven inputs. The [manifest](Twelve.tsv) records the SHA-256 and decision for each generated SMT-LIB file. This proves the assertions and the endpoint. $\square$

## Examples

| Gap list | Length | $(a_1,a_2,a_3,a_4,a_5,a_6)$ | $N$ | Endpoint |
|---|---:|---|---:|---:|
| Eleven ones followed by a two | 25 | $(1,1,1,1,1,1)$ | 12 | 12 |
| Ten zeros followed by $1,2$ | 15 | $(2,1,1,1,1,1)$ | 8 | 7 |
| $(2,2,0,3,1,0,3,3,2,2,3,2)$ | 35 | $(2,3,4,3,2,2)$ | 27 | 17 |
| $(84,1,4,0,22,3,0,19,0,3,16,7)$ | 171 | $(25,25,20,20,22,35)$ | 226 | 85 |

The second example uses an earlier row for the terminal repeat. Its last row is disjoint from the preceding row.

## Reproduction

[Twelve.lean](Twelve.lean) uses horizontal-first coordinates, with parameter $s$ in the Lean code equal to the number of ones here. The module proves the color changes, orbit obstruction and complementary obstruction. The theorem `twelve_endpoint` takes the externally decided repeat inequalities as hypotheses. All six reported declarations use only a subset of propositional extensionality, classical choice and quotient soundness. The external query generation and solver answers are outside the Lean kernel.

In a matching Lean 4.36.0 environment with Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), run

~~~sh
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
for p in OddDilation SparseGaps RowCuts Eleven Terminal; do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$p.olean" "$p.lean" || exit 1
done
lean -j1 -DautoImplicit=false -DwarningAsError=true Twelve.lean
python -B check_twelve.py
~~~

The direct factor test checks the displayed examples and 22,150 rotation classes of twelve gaps in $\{0,1,2\}$ with odd sum. It also checks the actual pair of rows sharing a column whenever a centered window has even sum. Those finite comparisons supplement the unbounded arithmetic decisions.

Use Python 3.10 or later with `z3-solver==5.5.0.0` to reproduce the integer queries. The first command solves all seven and emits them. The second emits them without solving. Add `--only none45` to select the double-cover case alone.

~~~sh
python -B check_twelve.py --skip-literal --solver z3 --dump queries
python -B check_twelve.py --skip-literal --dump queries
~~~
