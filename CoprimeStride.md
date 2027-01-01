# Coprime strides preserve the total number of abelian-square types

Let $w$ be a circular binary word of length $n>0$ containing $r$ ones. A type $(h,x)$ records the half-length and the number of ones in either half of an abelian square. Let $N(w)$ count distinct types with $1\le 2h\le n$. This is equivalent to counting nonempty pairs of letter counts $(x,h-x)$.

**Theorem.** Let $q$ be a positive integer coprime to $n$. Suppose every factor of length $q$ in the periodic word has either $b$ or $b+1$ ones. Make a new word $v$ of length $n$ by reading the consecutive blocks of $q$ letters starting at positions $0,q,2q,\ldots,(n-1)q$. Write the number of ones in each block minus $b$. Then

$$
|v|_1=qr-bn,\qquad N(v)=N(w).
$$

This holds for both even and odd $n$. Only one block length has to satisfy the count condition. The transformation can change which half-lengths occur and their individual counts.

**Consequence for odd circles.** A word meeting the block condition satisfies the endpoint of [Bhattacharjee's Conjecture 5.5](https://hexagonmath.org/pdf/2610.00473v2#page=10) whenever $\min(qr-bn,n-qr+bn)\le7$. Indeed [Schubr, Proposition 11.1](https://research.luminaryoddities.org/LO-2026-0325/v/1/files/Abelian_Square_Type_Prefixes.pdf#page=11) gives the endpoint for the transformed word. Section 7 of that paper treats at most six occurrences. Proposition 11.1 handles seven by a separate argument.

If every one of $w$ is isolated, take $q=2,b=0$. The new word has exactly $t=n-2r$ zeros. Thus **all isolated-one circles with positive odd excess $t\le7$ satisfy the endpoint**, without any bound on $r$. This deduction uses Schubr's small-content theorem. The [direct proof up to five](IsolatedLetters.md) has a separate Lean verification independent of that external result. A further criterion below works for unbounded $t$ and is also fully checked in Lean.

## Proof of the stride identity

Use the prefix count $P$ on $\mathbb Z$ with $P(0)=0$ and $P(i+n)=P(i)+r$. The new prefix count is $Q(i)=P(qi)-bi$. This gives the asserted content of $v$.

Call $(h,x)$ a step of $P$ if some $i$ satisfies

$$
P(i+h)=P(i)+x,\qquad P(i+2h)=P(i)+2x.
$$

Adding any multiple of $(n,r)$ to a step preserves this property. Negating a step also preserves it by reversing the progression. Consider the finite set $F(P)$ of steps with $0\le h<n$. In this range $0\le x\le h$. For $h>0$, the map $(h,x)\mapsto(n-h,r-x)$ exchanges the two strict sides of the half-period. There is one type at $h=0$, namely $(0,0)$. There is at most one at $2h=n$, since such a step forces $2x=r$. Consequently

$$
N(w)=\left\lfloor |F(P)|/2\right\rfloor.
$$

This is the prefix-count version of the signed-step argument in [Schubr, Sections 5 and 8](https://doi.org/10.5281/zenodo.24724493), with the middle type included when it exists.

A step $(h,x)$ of $Q$ gives $(qh,x+bh)$ for $P$. Put $m=\lfloor qh/n\rfloor$. The map

$$
(h,x)\longmapsto (qh-mn,\ x+bh-mr)
$$

therefore sends $F(Q)$ into $F(P)$. It is injective. The first coordinate determines $h$ modulo $n$ because $q$ is invertible, and then the second determines $x$.

Choose integers $d,c$ with $qd=1+cn$. We have

$$
Q(di)=P(i)+(cr-bd)i.
$$

This gives an injection in the reverse direction by the same argument, which also works for a negative stride. Thus $|F(Q)|=|F(P)|$ and the floor formula proves the theorem. $\square$

## A second transfer for isolated ones

Use the gap notation of [IsolatedLetters.md](IsolatedLetters.md). Write the word as a cyclic concatenation of $(10)^{d_i}0$ for $0\le i<t$, where $t$ is positive and odd and $\sum_i d_i=r>0$. The stride-two transformation has $2r$ ones and $t$ zeros. Up to rotation, its gaps of ones between successive zeros are

$$
d_0+d_1,\ d_2+d_3,\ \ldots,\ d_{2i}+d_{2i+1},\ \ldots,\quad 0\le i<t
$$

with indices modulo $t$. To see this, a zero in the new word corresponds to an original $00$ starting at the zero immediately before an unpaired zero. The distances between these starts are $2d_i+1$ up to cyclic indexing. Reading every other position visits every original start, and the next such start in this reading is two unpaired zeros further on. The combined distance is $2(d_i+d_{i+1}+1)$, giving the claimed gap after division by two.

By the [sparse-gap theorem](SparseGaps.md) the following sufficient condition now holds for arbitrary positive odd $t$.

$$
\min_i(d_i+d_{i+1})\ge 6\lfloor t/2\rfloor
\quad\Longrightarrow\quad
N(w)\ge r+\lfloor t/2\rfloor.
$$

The condition concerns sums of neighboring gaps in the compressed description. No individual $d_i$ needs to satisfy this threshold.

## Examples and limits

The first three transformations start with both $00$ and $11$, so stride two is unavailable.

| $w$ | $q$ | $b$ | $v$ | Minority count | Common $N$ |
|---|---:|---:|---|---:|---:|
| `00100100101011011` | 3 | 1 | `00001100011000111` | $8\to7$ | 13 |
| `0001001001100110011` | 4 | 1 | `0011100111011101111` | $8\to6$ | 15 |
| `00011000110100111` | 5 | 2 | `00000110010001011` | $8\to6$ | 12 |

For the gap list $(92,1,13,18,3,11,3)$ from the [earlier limitation](IsolatedLetters.md), the midpoint bound gives $143$ against a target of $144$. The transformed word has seven zeros, so the small-content transfer proves the endpoint. The direct count is $263$ on both words.

For $(860,5,30,150,30,105,160,20,160)$ the length is $3049$. The earlier midpoint bound gives $1523$ against a target of $1524$. This time $t=9$ and the minimum neighboring sum is $35$, above the required $24$. The sparse-gap transfer proves the endpoint. The direct count is $3162$ on both words.

The restrictions have concrete effects.

* At $q=3$ the word `000001001` gives `011011011` with $b=0$. The totals are $5$ and $4$. Here $\gcd(q,n)=3$.
* For `0001110` the two-letter blocks have counts $0,1,2$. No baseline yields binary letters throughout.
* The valid stride-two change `0000101` to `0011011` preserves $N=4$ while changing the number of types at half-length one from one to two. Hence the method transfers the endpoint without preserving prefix counts.

## Verification

[CoprimeStride.lean](CoprimeStride.lean) proves `BinaryCircle.Prefix.invariant` and `blocks_count` for binary prefix functions. `BinaryCircle.Circle.read_count` identifies the prefix count with the existing staircase count for arbitrary positive letter contents. The declarations `stride_count` and `paired_sparse` formalize the stride-two correspondence and the neighboring-gap consequence. Only the small-content corollary invokes the external result of Schubr.

[check_stride.py](check_stride.py) independently reads all factors for half-lengths up to $n-1$ and compares the exact signed sets under the displayed map. All 777 nonconstant rotation classes of lengths 2 through 12 were tested with all coprime strides below the period. There were 2,111 applicable transformations, including 1,195 of even-length words, and 2,226 strides excluded by the binary count condition. The larger examples use literal half-length counts on the original and transformed words.

Tests use Lean 4.36.0, Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), and Python 3.10+. From the source directory in a matching Mathlib environment, run

~~~sh
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
lean -j1 -DautoImplicit=false -DwarningAsError=true -o OddDilation.olean OddDilation.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o SparseGaps.olean SparseGaps.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true -o IsolatedLetters.olean IsolatedLetters.lean
lean -j1 -DautoImplicit=false -DwarningAsError=true CoprimeStride.lean
python -B check_stride.py
~~~

The Lean file reports the axioms of the six principal declarations. All use only propositional extensionality, classical choice and quotient soundness.
