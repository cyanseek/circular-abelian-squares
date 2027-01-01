# Up to ten occurrences of one letter in odd binary circles

An abelian square is a word made of two successive halves with the same letter counts. Its type here is the pair of counts in **one half**. For a binary circle $w$, let $N(w)$ count distinct types of nonempty abelian squares, across all starting positions and lengths at most $|w|$.

**Theorem (computer-assisted).** If $|w|$ is odd and one letter occurs at most ten times, then

$$
N(w)\ge (|w|-1)/2.
$$

There is no bound on the number of copies of the other letter. In fact the row graph defined below is connected in this range. Its connectivity can fail with eleven occurrences.

This concerns the endpoint of [Bhattacharjee, Conjecture 5.5](https://hexagonmath.org/pdf/2610.00473v2#page=10). [Schubr, Proposition 11.1](https://research.luminaryoddities.org/LO-2026-0325/v/1/files/Abelian_Square_Type_Prefixes.pdf#page=11) proves the endpoint with at most seven copies of a letter. His [combined second edition](https://doi.org/10.5281/zenodo.24794748) treats eight copies in a separate problem for linear words. The stronger assertion about every cutoff on half-lengths is already false. The cases added here are eight, nine and ten in the circular endpoint problem.

The proof combines the interval description of types with a cut test on a small graph. The use of intervals and unbounded integer queries follows Schubr, Sections 7 and 11. For a related graph argument see his Section 13, which uses signed residues. Our graph uses only nonnegative coordinates. The logical reduction is checked in [Lean](RowCuts.lean). The last step consists of external linear integer decisions, reproduced by [check_rows.py](check_rows.py). This distinction matters because the Lean kernel does not check the solver answers.

## Reduction to intersections

Let $r$ be the number of ones, $s$ the number of zeros and $r+s$ odd. Label a letter with at most ten occurrences by $1$. Constant words are immediate. Set $m=\lfloor r/2\rfloor$ and $U=\lfloor s/2\rfloor$. Include the empty type, and let $R_k$ be the set of possible zero counts for a half containing $k$ ones. Thus

$$
N(w)+1=\sum_{k=0}^m |R_k|,\qquad
\bigcup_{k=0}^m R_k=\{0,\ldots,U\}.
$$

The second identity and the nonemptiness of each row follow from the [two projection lemmas](README.md#the-projections), interchanging letters as needed.

Join distinct row indices whose sets intersect. If this graph is connected, order the rows from a root by increasing distance. Each row after the first has at least one member already present in an earlier row. Consequently $N(w)+1\ge U+1+m$. For odd length, $U+m=(|w|-1)/2$, as required.

Here is a sufficient set of tests, with an integer $0\le t\le m$.

1. For each $1\le k\le t$, the row $R_k$ meets some row $R_j$ with $0\le j<k$.
2. Every nonempty subset of $\{t+1,\ldots,m\}$ has a link to its complement in $\{0,\ldots,m\}$.

Indeed, a component missing row zero cannot contain an index at most $t$, by taking its least element. The second test then rules out the entire component.

## Integer formulation

Write the circle as $1\,0^{g_0}\,1\,0^{g_1}\cdots1\,0^{g_{r-1}}$, allowing zero gaps. Extend the gaps periodically and put $P_0=0$, $P_{i+1}-P_i=g_i$. In the staircase with zeros horizontal and ones vertical, the horizontal coordinates at height $i+1$ form $[P_i,P_{i+1}]$. For $1\le k\le m$ consider the three integer intervals

$$
[a,b]=[P_i,P_{i+1}],\qquad
[c,d]=[P_{i+k},P_{i+k+1}],\qquad
[e,f]=[P_{i+2k},P_{i+2k+1}].
$$

A horizontal step $x$ is feasible precisely when $0\le x\le U$ and the three intervals $[a,b]$, $[c-x,d-x]$, $[e-2x,f-2x]$ have a common integer. Comparing the three lower endpoints with all three upper endpoints gives

$$
L_{ik}=\max\{c-b,e-d,\lceil (e-b)/2\rceil\},\qquad
H_{ik}=\min\{d-a,f-c,\lfloor(f-a)/2\rfloor,U\}.
$$

Here $c\ge b$ automatically. A feasible first vertex and the other two vertices in arithmetic progression give two consecutive factors with equal counts. The parity-independent bounds $2x\le s$ and $2k\le r$ enforce the one-circuit restriction. Conversely each occurrence provides such a triple. The intervals repeat as $i$ advances by $r$, so

$$
R_k=\bigcup_{i=0}^{r-1}[L_{ik},H_{ik}]\cap\mathbb Z
\quad (k>0),\qquad
R_0=[0,\lfloor\max_i g_i/2\rfloor]\cap\mathbb Z.
$$

An interval with its endpoints reversed is empty.

For each proposed cut the program asks for a separating word. Its free variables include nonnegative integers $g_i,U$ with

$$
\sum_i g_i=2U+(1-(r\bmod 2)).
$$

A rotation places a largest gap at zero. A reflection if necessary gives $g_1\ge g_{r-1}$ without changing the sets of types, since reversing an abelian square interchanges and reverses its halves. There is no upper bound on the gaps. Linear inequalities force each interval endpoint exactly. For example, writing $A=c-b$, $B=e-d$, $C=e-b$, the lower endpoint satisfies

$$
L\ge A,\quad L\ge B,\quad 2L\ge C,\quad
(L=A\ \lor\ L=B\ \lor\ 2L\le C+1).
$$

The upper endpoint uses the analogous reversed inequalities. Every row is required to have a nonempty interval, which the projection lemma ensures. To forbid a link, impose on every interval pair $[a,b],[c,d]$ across it

$$
a>b\quad\lor\quad c>d\quad\lor\quad b<c\quad\lor\quad a>d .
$$

For each initial test, forbid all links between row $k$ and strictly earlier rows. For each remaining test, forbid all links between the specified subset and its complement. A failure of either test gives a model of its query. The result for $r=1$ needs no query, since the row graph has one vertex.

### An extra constraint for the central cut

At $r=10$ consider the cut separating $\{3,4,5\}$ from $\{0,1,2\}$. Divide the ten cyclic gaps into two consecutive windows of five. Write $A,B,C$ for the sum of the first two gaps, the middle gap and the sum of the last two in one window. The window is centered if $|A-C|\le B$. In this case its horizontal midpoint lies in the middle gap.

The two window sums have opposite parities because $s$ is odd. If both windows in a pair were centered, choose the even one starting at $i$. Put $x=(P_{i+5}-P_i)/2$. Take the first, middle and last horizontal coordinates to be $P_i,P_i+x,P_{i+5}$. Heights $(i+1,i+3,i+5)$ realize $(2,x)$ in the order (ones, zeros). Heights $(i,i+3,i+6)$ realize $(3,x)$. Thus rows two and three would intersect.

The query therefore requires, for each of the five complementary pairs of windows, that at least one member has $A>B+C$ or $C>A+B$. This follows from the absence of a link across the cut for odd words of the indicated content. No assumption on a particular word is added.

### Results

The following are unbounded integer decisions. A row of the table groups queries with the same parameter $r$.

| Ones $r$ | Initial cutoff $t$ | Initial queries | Remaining cuts | Z3 unsatisfiable |
|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 0 | 1 |
| 3 | 1 | 1 | 0 | 1 |
| 4 | 2 | 2 | 0 | 2 |
| 5 | 2 | 2 | 0 | 2 |
| 6 | 2 | 2 | 1 | 3 |
| 7 | 2 | 2 | 1 | 3 |
| 8 | 4 | 4 | 0 | 4 |
| 9 | 2 | 2 | 3 | 5 |
| 10 | 2 | 2 | 7 | 9 |

All 30 queries were unsatisfiable in Z3, including the 18 for $r=8,9,10$. The [query manifest](RowCuts.tsv) lists the SHA-256 of each generated SMT-LIB file and the result. This proves the graph assertion and hence the endpoint. $\square$

**Consequence for isolated letters.** Suppose every one in an odd circle is isolated. Let the excess of zeros over ones be $d$. By the [coprime stride-two transformation](CoprimeStride.md#a-second-transfer-for-isolated-ones), $N$ equals that of another word of the same length with $d$ zeros. The theorem gives the endpoint for $d\le 9$, regardless of the sizes of the alternating blocks. More generally any applicable coprime stride that leaves at most ten occurrences of one letter suffices.

## Limits of the method

* With nine ones and gaps $(7,2,0,0,3,6,0,2,0)$, row three is $\{8,9,10\}$ and the earlier rows have union $\{0,\ldots,7\}$. Row four is $\{6,7,8,9,10\}$, linking the two sides. An argument requiring every row to meet a strictly earlier row would fail on this word.
* The circle $000000000110000111000111111$ has eleven ones. Row five is $\{7,8\}$ while the union of the other five rows is $\{0,\ldots,6\}$. Its row graph is disconnected. The actual number of types is $22$, above the endpoint $13$. Thus a different counting argument is needed to go beyond ten in general.

## Reproduction

[RowCuts.lean](RowCuts.lean) uses the earlier orientation in which the first coordinate is horizontal. Its parameters $(r,s)$ are therefore $(s,r)$ in the notation of this note, and it stores a type as (zeros, ones). The main declarations are as follows.

* `finite_row` proves the finite interval representation of each row.
* `encode_low`, `encode_high` and `encode_disjoint` justify the linear comparisons.
* `complementary_link` and `ten_constraint` prove the central-cut constraint, first for $4k+2$ vertical letters and then for ten.
* `reduced_endpoint` derives the endpoint from the two families of intersection tests.

The symmetry normalization, generation of the finite list of queries and solver decisions are outside Lean. The Lean check uses version 4.36.0 and Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Each of the twelve reported declarations uses only propositional extensionality, classical choice and quotient soundness. In a matching Mathlib environment run

~~~sh
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
lean -j1 -DautoImplicit=false -DwarningAsError=true -o OddDilation.olean OddDilation.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o SparseGaps.olean SparseGaps.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true RowCuts.lean
python -B check_rows.py
~~~

The plain Python check scans literal factors and compares complete sets of pairs for 44,284 ordered tuples of 2 through 10 gaps in $\{0,1,2\}$ with odd word length. It also checks a length-175 example with 222 types and both controls above. These bounded checks test the implementation. The proof for arbitrary gaps uses the integer queries.

For the solver runs use Python 3.10 or later with `z3-solver==5.5.0.0` installed. The first command checks the new cases. The second includes all smaller cases and writes the files for comparison with the manifest. The last command is an optional second solver run using `cvc5==1.5.0` on the emitted SMT-LIB. Z3 is used to construct the formulas even for that run.

~~~sh
python -B check_rows.py --solver z3
python -B check_rows.py --solver z3 --size 2 3 4 5 6 7 8 9 10 --dump queries
python -B check_rows.py --solver cvc5 --size 2 3 4 5 6 7 8 9 10
~~~

Both Z3 and cvc5 returned unsatisfiable for all 30 formulas. The two solvers used byte-identical inputs. This cross-check tests the decision step. They share the same generator.

Use `--skip-literal` to omit the direct factor comparisons, and `--only r10-to5-cut345` to replay the central cut alone. The program requires the solver result to be unsatisfiable for every selected case. The query hashes refer to exact bytes with LF endings in the indicated Z3 version.

The proof and programs were developed using OpenAI Codex (GPT-6.3 Astra).
