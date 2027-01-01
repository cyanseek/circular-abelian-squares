# A minimum-gap theorem for abelian-square types in odd binary circles

## Result

Take a circular binary word with $r>0$ ones and $s>0$ zeros, with $r+s$ odd. Write it cyclically as

$$
1^{g_1}0\,1^{g_2}0\cdots 1^{g_s}0,
\qquad g_i\ge 0,\qquad \sum_i g_i=r .
$$

Let $N$ count distinct pairs of letter counts in one half of a nonempty abelian square of length at most $r+s$. Put $m=\min_i g_i$.

**Theorem 1.** For every integer $T$ with $0\le T\le s$ and $3T\le m$,

$$
N\ge \lfloor r/2\rfloor+\lfloor T/2\rfloor.
$$

In particular, the endpoint of [Bhattacharjee's Conjecture 5.5](https://hexagonmath.org/pdf/2610.00473v2#page=10) holds whenever $m\ge 6\lfloor s/2\rfloor$. There is no upper bound on any gap and no requirement of a common divisor. Both letter counts and the number of runs can grow arbitrarily.

**Theorem 2.** The same endpoint holds under a separate local balance condition. For each $k$ with $0\le k<\lfloor s/2\rfloor$, take any $2k+1$ consecutive gaps. The sums of the first $k$ and the last $k$ must differ by at most the middle gap. This condition can hold far below the minimum-gap threshold.

The first theorem uses the cumulative variation of sums of consecutive gaps. Even a short initial range of window sizes can supply all the extra types required by the endpoint. The second theorem needs only one witness at each size.

## Counting types

Use the lattice encoding from [the dilation note](README.md). The horizontal coordinate in row $i$ varies in $[X_{i-1},X_i]$, where $g_i=X_i-X_{i-1}$ and $X_{i+s}=X_i+r$. Write $A$ for the augmented type set that includes $(0,0)$. A pair $(y,k)$ belongs to $A$ precisely when it is a step of three path vertices in arithmetic progression, with $0\le 2y\le r$ and $0\le 2k\le s$.

Put $R=\lfloor s/2\rfloor$. Let $b_k$ be the number of integers $y$ with both $(y,k)$ and $(y,k+1)$ in $A$. By the projection lemma, every $y$ between zero and $\lfloor r/2\rfloor$ occurs in $A$. For each $y$ reserve the pair with largest second coordinate. All pairs counted by $b_k$ at their lower row are distinct from these reserved pairs and from one another. Removing the zero type from the total therefore gives

$$
N\ \ge\ \lfloor r/2\rfloor+\sum_{k=0}^{R-1}b_k.
$$

### A single window

Write

$$
W_k(i)=X_{i+2k+1}-X_i,
\quad l_k=\min_i W_k(i),\quad u_k=\max_i W_k(i),
\quad d_k=u_k-l_k,\quad d=d_0.
$$

Some $W_k(i)$ is even. Otherwise summing the $s$ odd values gives parity $s$, but the sum is $(2k+1)r$, of opposite parity.

For a window with endpoints $a=X_i$ and $c=X_{i+2k+1}$, the balance condition of Theorem 2 is exactly

$$
X_{i+k}\le (a+c)/2\le X_{i+k+1}.
$$

If $c-a=2y$, use first and last vertices with horizontal coordinates $a,c$ in rows $i+1,i+2k+1$ to obtain $(y,k)$. Using the same coordinates in rows $i,i+2k+2$ gives $(y,k+1)$. Both have their middle vertex in row $i+k+1$. Thus Theorem 2 follows from $b_k\ge 1$.

### A whole interval

Assume $(2k+1)d\le 2m$ and $k<R$. Then every window of this size satisfies the balance condition, since the two side sums differ by at most $kd\le m$. Moreover $d_k\le (2k+1)d\le 2m$.

Every integer $y$ with $l_k\le 2y\le u_k$ contributes to $b_k$. To get $(y,k)$, take a longest window, so $c-a=u_k$. Let $q=\lfloor(a+c)/2\rfloor$. The middle vertex with coordinate $q$ lies in the required row. Since $0\le c-a-2y\le 2m$, the two coordinates $q-y,q+y$ lie respectively in $[a,a+m]$ and $[c-m,c]$. These intervals belong to rows $i+1$ and $i+2k+1$.

For $(y,k+1)$ take a shortest window, now with $c-a=l_k$. With the same midpoint rule, $0\le 2y-(c-a)\le 2m$ puts the endpoints in $[a-m,a]$ and $[c,c+m]$, on rows $i$ and $i+2k+2$. All bounds are integral, so the single rounding at the midpoint is harmless. This proves

$$
b_k\ge 1,\qquad 2b_k\ge d_k
\qquad\text{when }(2k+1)d\le 2m.
$$

## Why a short range is enough

For all $i,j\ge 0$, placing two windows consecutively and subtracting all but their first gap gives

$$
W_i(p)+W_j(p+2i+1)-W_{i+j}(p+1)=W_0(p).
$$

Taking ranges yields $d_i+d_j+d_{i+j}\ge d$. In consequence, for $L\ge 1$,

$$
3\sum_{i=0}^{L-1} d_i\ \ge\ (L+1)d.
$$

Here is the induction. Let $S_n=\sum_{i=0}^n d_i$. Sum the three-range inequality over $i=1,\ldots,n-1$ with $j=n-i$. This gives

$$
2S_n+(n-3)d_n\ge (n+1)d.
$$

We need $3S_n\ge(n+2)d$. This is immediate at $n=0$, and for $n=1,2$ follows from the last display and nonnegativity. At $n\ge 3$ rewrite the display as

$$
(n-1)S_n\ge(n+1)d+(n-3)S_{n-1}.
$$

The induction hypothesis yields $3(n-1)S_n\ge n(n+1)d$, which suffices.

## Proof of Theorem 1

The case $s=1$ follows from the projection alone. Suppose $s\ge 2$.

* If $d\ge T$, use $k=0$ and all integers $y$ with $m\le 2y\le m+T$. The longest gap supplies $(y,0)$. The shortest gap supplies $(y,1)$ by the outward construction above, since $T\le m$. Thus $2b_0\ge T$.
* If $d<T$, take the largest $L\le R$ such that $(2k+1)d\le 2m$ for every $0\le k<L$. We have $L\ge 1$. If $L=R$, then $\sum b_k\ge R$. Otherwise $(2L+1)d>2m\ge 6T$, and
  $$
  2\sum_{k=0}^{L-1} b_k\ \ge\
  \sum_{k=0}^{L-1}d_k\ \ge\
  \frac{(L+1)d}{3}>T.
  $$

In either case the projection estimate proves Theorem 1. Taking $T=2\lfloor s/2\rfloor$ gives the endpoint. $\square$

## Direct checks and limits

These examples use actual factor counts. In the second row the first six gaps are 36, then five are 47 and the last is 46.

| Gaps | Applicable argument | Length | $N$ | Required |
|---|---|---:|---:|---:|
| $24,30,36,50,63,78,41,29$ | Large spread | 359 | 328 | 179 |
| $36,36,36,36,36,36,47,47,47,47,47,46$ | Sum of ranges | 509 | 350 | 254 |
| $2,2,3,4,3,4,3,4$ | Local balance | 33 | 20 | 16 |

The first two examples violate the local balance condition. In the second, $d_0,d_1,d_2$ are $11,33,55$, and $L=3<R=6$. The third example is well below the sparse threshold. All three have more than six runs and more than seven letters of each kind. The check also subtracts every possible uniform even number from the gaps and verifies that these tests, the even-run criterion, and the height-range criterion of [Schubr, Section 5](https://research.luminaryoddities.org/LO-2026-0325/v/1) still do not apply.

Odd length is essential for the local balance result. The equal gaps $1,1,1$ give the alternating circle of length six, with one type. Also, overlaps need not occur at every row of an arbitrary odd word. Gaps $9,4,1,2,1,1,4$ give $b_0,b_1,b_2=4,3,0$ and $N=22$. The two results leave the unrestricted endpoint open.

## Reproduction

[SparseGaps.lean](SparseGaps.lean) imports [OddDilation.lean](OddDilation.lean) for the circle model and the projection lemma. The final results are `sparse_lower`, `sparse_endpoint` and `balanced_endpoint` in the namespace `BinaryCircle.Circle`. Each uses only propositional extensionality, classical choice and quotient soundness.

With the [same Lean and Mathlib versions](README.md#reproduction), run these commands from the directory containing the files, in a shell with the Mathlib project environment active.

~~~sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -DautoImplicit=false -DwarningAsError=true -o OddDilation.olean OddDilation.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true SparseGaps.lean
python -B check_sparse.py
~~~

[check_sparse.py](check_sparse.py) imports the literal factor counter from [check.py](check.py). It checks 10,918 small gap vectors and 251 nonconstant vectors at the sparse threshold, as well as the examples and controls. No finite computation enters the general proofs.

**Related work.** Deep Bhattacharjee, [The minimum number of distinct abelian squares in a binary circular word](https://hexagonmath.org/2610.00473v2), 22 October 2026, Conjecture 5.5. Scott Schubr, [Few abelian squares in binary words](https://doi.org/10.5281/zenodo.24794748), edition 2, 3 December 2026, on the refuted prefix version and prior endpoint families.
