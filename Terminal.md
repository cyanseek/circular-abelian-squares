# The last row on the even side of an odd binary circle

An abelian square has two consecutive halves with the same letter counts. Write $N(w)$ for the number of distinct pairs of counts in **one half**, among nonempty abelian squares of length at most $|w|$ in the binary circle $w$.

**Terminal-row theorem.** Suppose $w$ has $2m>0$ ones and an odd number $s$ of zeros. Put $U=(s-1)/2$. For each $k$, let $R_k$ be the set of zero counts in a half with $k$ ones. Include the empty type $(0,0)$. Then $R_m$ is an integer interval ending at $U$, and

$$
R_m\cap\bigcup_{j=0}^{m-1}R_j\ne\varnothing.
$$

The earlier row can be far away. The proof locates a repeated column at **every** crossing of a pair of opposite gap sums. Distinct values at these crossings give a quantitative bound. A second argument combines centered windows of different widths to count additional repeats. Together they prove the [endpoint inequality of Bhattacharjee, Conjecture 5.5](https://hexagonmath.org/pdf/2610.00473v2#page=10) for a family with unbounded letter counts, and a strict improvement on that family.

These results have direct proofs and [Lean formalizations](Terminal.lean). They do not require the external solver results in the earlier fixed-content notes.

## 1. Finding a common column

Write $w$ as the cyclic concatenation of $1\,0^{g_i}$ for $0\le i<2m$, and extend the nonnegative gaps periodically. Take $P_0=0$ and $P_{i+1}-P_i=g_i$, so $P_{i+2m}=P_i+s$. In the staircase with zeros horizontal, the available horizontal coordinates after $i+1$ upward steps form the integer interval $I_i=[P_i,P_{i+1}]$.

For $0\le k\le m$ and $0\le x\le U$, the [three-vertex test](RowCuts.md#integer-formulation) is

$$
x\in R_k
\quad\Longleftrightarrow\quad
\exists i,z:\ z\in I_i,\quad z+x\in I_{i+k},\quad z+2x\in I_{i+2k}.
$$

First take $k=m$. Both $z$ and $z+2x-s$ lie in $I_i$. For any $x\le y\le U$, move the first coordinate $z$ left by $y-x$ and the last coordinate right by the same amount, leaving the middle one fixed. Both adjusted coordinates, after subtracting $s$ from the last one, are still between $z+2x-s$ and $z$. Thus $y\in R_m$. Nonemptiness follows from projection or the construction below. This interval property also holds when $s$ is even, with $U=\lfloor s/2\rfloor$.

Now assume $s=2U+1$. Define

$$
B_i=P_{i+m}-P_i.
$$

Since $B_i+B_{i+m}=s$, some $B_i$ are at most $U$ and others are at least $U+1$. Call $i$ a crossing if

$$
B_i\le U,\qquad B_{i+1}\ge U+1 .
$$

There is at least one crossing. Fix any one of them. Let $a=P_i$, $b=P_{i+1}$ and $g=b-a$. The two inequalities say

$$
[a+U,b+U+1]\subseteq I_{i+m}.
$$

In particular $g_{i+m}\ge g+1$. Set

$$
x=U-\lfloor g/2\rfloor,\qquad d=s-2x=2\lfloor g/2\rfloor+1 .
$$

We have $0\le x\le U$ and $g\le d\le g+1$.

**The terminal witness.** Start at $z=a+U+d$ in $I_{i+m}$. Subtract $s$ from the middle and last coordinates. They become $a+\lfloor g/2\rfloor$ in $I_i$ and $a+U$ in $I_{i+m}$, respectively. This gives $x\in R_m$.

**An earlier witness.** Choose the least positive $h$ for which $g_{i-h}$ or $g_{i+h}$ is positive. We have $h\le m$. All intervening gaps on both sides vanish, so $I_{i+h}$ begins at $b$ and $I_{i-h}$ ends at $a$. We can choose

$$
z'\in I_{i+h},\qquad z'-d\in I_{i-h}.
$$

When $d=g$ take $z'=b$. When $d=g+1$, extend the right endpoint by one if the right gap is positive, and otherwise extend the left endpoint by one to the left. In either case $b\le z'\le a+d$. The middle coordinate $z'+x$ lies in $[a+U,b+U+1]$, and the last coordinate $z'+2x=z'-d+s$ lies in $I_{i-h}+s$. The three interval indices are $i+h,i+m,i+2m-h$. This proves $x\in R_{m-h}$, as claimed. $\square$

## 2. Counting the two boundary rows

Use the repeat counts from [Eleven.md](Eleven.md#repeats-in-the-rows),

$$
a_k=\left|R_k\cap\bigcup_{0\le j<k}R_j\right|,\qquad
N(w)=U+\sum_{k=1}^m a_k.
$$

The identity follows by counting the first occurrence of each zero count separately, using [one-letter projection](README.md#the-projections). Define two sets

$$
D=\{\lfloor g_i/2\rfloor:i\text{ is a crossing}\},
\qquad E=\{g_i/2:g_i\text{ is even}\}.
$$

The theorem gives $a_m\ge |D|$. Every even gap $2x$ gives a shared point $x\in R_0\cap R_1$ using the bordering ones, so $a_1\ge |E|$. For $m\ge2$ the two rows are different. Consequently

$$
N(w)\ge U+|D|+|E|.
$$

### A family with a strict margin

Take any odd $m\ge3$ and nonnegative integers $b_0,\ldots,b_{m-1}$. Set

$$
g_i=b_i+(i\bmod 2),\qquad
g_{i+m}=b_i+1-(i\bmod 2),\qquad 0\le i<m.
$$

Here $s=2\sum b_i+m$ is odd. Since $m$ is odd, the relation $B_{i+1}-B_i=1-2(i\bmod2)$ holds for every index. Together with $B_{i+m}+B_i=s$, this gives $B_i=U+(i\bmod2)$. The crossings are exactly the even indices. In each pair the smaller gap $b_i$ occurs there. Thus

$$
D=\{\lfloor b_i/2\rfloor:0\le i<m\},\qquad
E=\{\lceil b_i/2\rceil:0\le i<m\}.
$$

In particular, if at least $(m+1)/2$ distinct even values occur among the $b_i$, then

$$
N(w)\ge U+m+1=\frac{|w|-1}{2}+1.
$$

The entries may include zero and may be arbitrarily far apart. For $b_i=2(i\bmod ((m+1)/2))$ the direct counts are

| $m$ | Length | Endpoint | Lower bound | Actual $N$ |
|---:|---:|---:|---:|---:|
| 7 | 57 | 28 | 29 | 46 |
| 11 | 133 | 66 | 67 | 127 |
| 29 | 871 | 435 | 436 | 1,302 |

## 3. Interior repeats from walks of centered windows

For this part the number $r$ of ones may have either parity, with $r+s$ odd. An edge of label $j$ joins gap indices $i$ and $i+2j-1$ if $1\le j\le\lfloor r/2\rfloor$ and the window of $2j-1$ gaps is centered. This means the difference in absolute value between the sum of its first $j-1$ gaps and that of its last $j-1$ gaps is at most its middle gap. Equivalently the midpoint of $P_i$ and $P_{i+2j-1}$ lies in $I_{i+j-1}$. We take edges in either direction on the integer line.

If the sum of the gaps on such an edge is even, the [midpoint argument](SparseGaps.md#a-single-window) gives a repeated coordinate in row $j$. In detail, take the endpoints $P_i,P_{i+2j-1}$ and their midpoint. The endpoints belong to intervals with indices $i,i+2j-2$ and also to those with indices $i-1,i+2j-1$. The two steps in the row coordinate are $j-1$ and $j$, respectively. Both use the same horizontal step.

Suppose a walk from $i$ to $i+tr$ with $t$ odd uses only labels in $A$. Then

$$
\sum_{j\in A}a_j\ge1.
$$

Indeed, if every row in $A$ had zero repeats, the sum of the gaps on each edge would be odd. Since the index difference on each edge is odd, $P_i-i$ modulo two would be unchanged along the whole walk. But its change is $t(s-r)$, which is odd. This contradiction proves the claim.

Several walks give separate repeats if their sets of row labels are pairwise disjoint. They can share vertices. In the original setting with $r=2m\ge4$, take a collection $\mathcal F$ of pairwise disjoint label sets in $\{2,\ldots,m-1\}$, each admitting such a walk. Combining the counts gives

$$
N(w)\ge U+|D|+|E|+|\mathcal F|.
$$

In particular $|D|+|E|+|\mathcal F|\ge m$ suffices for the endpoint. The walk test is finite. Reduce the indices modulo $2r$ and check whether any connected component contains both $i$ and $i+r$. An integer walk reduces to such a path. Conversely, lifting a path gives a net change by an odd multiple of $r$.

### A case requiring several window widths in this bound

Take the fourteen gaps
$(3,2,0,2,1,3,2,0,1,0,3,3,2,1)$.
Here $s=23$, $U=11$ and $D=E=\{0,1\}$. Indices are zero-based. The following pairs of centered edges each span one period.

| Row labels | Walk on the integer line |
|---|---|
| $\{4\}$ | $1\to8\to15$ |
| $\{2,6\}$ | $3\to6\to17$ |
| $\{3,5\}$ | $3\to8\to17$ |

Only label four by itself admits an odd-winding walk among the interior labels. Combining the three disjoint sets gives $11+2+2+3=18$, the desired endpoint. The literal count is $32$.

## 4. Limits

**The shared row need not be adjacent.** For $m\ge3$, take $2m-2$ zero gaps followed by $1,2$. The word is $1^{2m-1}0\,1\,00$. Its rows are

$$
R_0=R_1=\{0,1\},\qquad R_2=\cdots=R_{m-1}=\{0\},\qquad R_m=\{1\}.
$$

The pure types follow from the two longest runs. A half with one zero requires a factor containing two successive zeros. If those zeros are separated by the long run of $2m-1$ ones, each half must contain at least $m$ ones. If the two zeros are the adjacent pair, the first half can extend left by at most one occurrence of $1$. If the gap between the zeros has length one, the second zero is followed immediately by another zero, so its half contains at most one occurrence of $1$. The two smallest counts occur directly, and the terminal theorem supplies the last row. Thus the gap in row indices to the nearest shared row can be $m-1$.

**The restrictions matter.** With two ones and one zero, the first positive row and the terminal row coincide. Counting both contributions separately would overcount. With an odd number of ones the final row can be isolated, as in the [length-27 example](Eleven.md#examples). With even total length the word `10101010` has only $(0,0),(1,1),(2,2)$ after augmentation. Its terminal interval shares no point with any other row.

## 5. Verification

[Terminal.lean](Terminal.lean) uses horizontal-first coordinates, hence its letter totals are $(s,r)$ in the notation above. It proves the interval property, the construction for each crossing, the boundary count, the walk argument and its combination with the boundary count. The strict family appears as `paired_strict`. The sixteen reported declarations have no axioms outside propositional extensionality, classical choice and quotient soundness. In particular, no result of a solver is imported as an axiom.

[check_terminal.py](check_terminal.py) compares the actual type sets read from circular factors with the constructed repeated coordinates. It tests 14,440 ordered gap lists of even size and 16,192 of odd size, all giving odd total length. It also checks the paired family, the mixed walks, the cases $m=3,4,7,19,83$ of the distant shared row and the three controls.

Use Python 3.10 or later and Lean 4.36.0 with Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). In a matching Mathlib environment run

~~~sh
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
for p in OddDilation SparseGaps RowCuts Eleven; do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$p.olean" "$p.lean" || exit 1
done
lean -j1 -DautoImplicit=false -DwarningAsError=true Terminal.lean
python -B check_terminal.py
~~~
