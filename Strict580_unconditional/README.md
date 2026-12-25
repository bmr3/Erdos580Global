# A strict two-thirds tree-embedding bound for Erdős problem 580

**Unconditional, all finite orders, Lean 4.28.0.** This release replaces the
previous block-cycle argument by a robust connected reservoir and a
residual-density argument. No statement of Woodall's theorem is imported,
assumed, or used. No finite search over host graphs is needed.

## Theorem

Let $G$ be a simple graph on $n$ vertices having at least
$\lceil n/2\rceil$ vertices of degree at least $\lceil n/2\rceil$. Write
$k=\lfloor n/2\rfloor$. Then $G$ contains every tree on $m\ge1$ vertices with

$$1500000m\le1000001k,$$

equivalently,

$$m\le\left(\frac23+\frac1{1500000}\right)k.$$

A copy is an injective adjacency-preserving map; it need not be induced.
The integer inequality avoids real-number rounding. The theorem is
literal for both parities and all $n$; no asymptotic threshold or
additional minimum-degree, cycle, partition or tree-shape hypothesis is
present.

**Main Lean declaration:** `Erdos580.median_tree_all_orders_strict_literal`.
The older additive bound $3m\le2k+7$ is also retained; the declaration
`median_tree_all_orders_combined` gives either range under $m\le k$.
The theorem `strict_range_witness` proves that for every $k\ge6000000$
the new strict range includes an order beyond the old additive bound.
The leaf-sensitive theorem in `LeafSensitive.lean` is retained separately.

This is a partial result toward the full conjecture (which asks for
all $m\le k$). It does not claim to improve Zhao's large-order theorem,
prove the conjecture itself, determine an optimal constant, or establish
priority over all other work.

## Exact proof: the replacement of Woodall

For $A\subseteq V(G)$, write $d_A(v)=|N_G(v)\cap A|$ and $e(A)=|E(G[A])|$.
All set operations below are on finite vertex sets.

### 1. Reduction to a dense core

The even case is reduced to a counterexample with $|V|=2k$, a set $L$
of exactly $k$ vertices of degree exactly $k$, and $L^c$ independent
(`normalize_counterexample`). The reduction removes edges while preserving
the median-degree condition. Let $r$ be the number of leaves of the
forbidden tree, with $m\ge3$. The tree-free edge bound (Erdős–Sós,
included as the source proof of Erdős #548) and the fact that an
embedding of the internal tree into $L$ can be extended by greedy leaf
attachment give

$$k^2\le e(L)+k(m-2),\qquad
2e(L)\le (m-r-2)k.$$

Consequently $2k+r+6\le3m$. If the strict size inequality holds,
$500000(r+6)\le k$. Since $r\ge2$, $k\ge4000000$.

The verified high-core peeling lemma bounds the loss from removing
all vertices of $L$ with internal degree less than $8k/25$.
The resulting $J\subseteq L$, with $N=|J|$, satisfies

$$0.9999k\le N\le k,\qquad
d_J(v)\ge0.31N\quad(v\in J),\qquad e(J)\ge0.332N^2.$$

These implications are proved in `StrictCore.lean`, including all
integer roundings, using the exact induced-edge deletion identity
and the repeated-deletion tree-free bound in `HighCorePeeling.lean`.
The hard regime is not an assumption of the main theorem: it follows
from assuming a counterexample.

### 2. One reservoir, accessible from all usable vertices

Set

$$S'=\{v\in L^c:20d_J(v)\ge N\},\quad H=J\cup S',\quad s=\lfloor N/25\rfloor.$$

We prove there is $R\subseteq J$, $|R|=s$, with

$$d_R(v)\ge0.29s\ (v\in J),\qquad
d_R(v)\ge0.03s\ (v\in H),\qquad e(R)\ge0.325s^2.$$

Here $s\ge159984$ and $2k\le52s$. Choose a uniform $s$-subset of $J$.
The source modules `FiniteSampling` through `GraphSampling` prove the
finite averaging, exponential moment and exact expectation identities
without any independence assumption. Specifically, for a replacement
Lipschitz constant $c$ the lower-tail probability for deviation $u$ is at most

$$\exp\big((53/400)st^2c^2-tu\big)\quad(0\le t,\ tc\le1/8).$$

For a vertex, $c=1$, $t=.04$, and the deviation is $.02s$; the bound is
at most $\exp(-.00058s)$. The sum over all usable vertices is at most
$52s\exp(-.00058s)<1/4$ (the proof uses a finite Taylor lower bound
for the exponential). For density,
$\mathbb E e(R)\ge.332s(s-1)\ge.331s^2$; use
$c=s$, $t=1/(50s)$ and $u=.006s^2$, giving
$\exp(-.000067s)\le\exp(-9)\le4!/9^4<1/4$.
The sum of failure probabilities is less than one; a suitable sample
exists. The exact integer and real arithmetic is kernel checked in
`ReserveExistence.lean`.

### 3. Robust connectedness and diameter

Let $U$ be the occupied host vertices and suppose $|U\cap R|\le s/50$.
Then $K=R\setminus U$ has internal minimum degree at least $.27s$ and
$e(K)\ge.305s^2$, by deleting at most $.02s$ vertices of $R$.

If $K$ were disconnected, split it into two nonempty parts with no
cross-edge, of sizes $a,b$. The minimum-degree bound implies
$a,b\ge.27s$ and $a+b\le s$. Hence

$$2e(K)\le a^2+b^2\le(.73^2+.27^2)s^2=.6058s^2<.61s^2,$$

contradicting the density bound. For any shortest walk of length at
least nine in $G[K]$, take the vertices at positions $0,3,6,9$.
Their open neighborhoods in $K$ are pairwise disjoint (a common
neighbor would shorten the corresponding segment). Their total size
is at least $4(.27s)>s$, impossible. Thus any two vertices of $K$
are joined by a simple path of length at most eight. These facts are
formalized in `ReserveConnectivity.lean`.

### 4. A long fresh path always exists outside the reservoir

For any occupied set $U$ with $1500000|U|\le1000001k$, let

$$F=H\setminus(U\cup R),\quad Q=J\setminus(U\cup R),\quad
D=L\setminus J,\quad E=L^c\setminus S'.$$

We have $|Q|\ge.29k$ and $k-|U|-|R|-|D|\ge.29k$.
For each $q\in Q$, the exact degree $k$ yields

$$k\le d_F(q)+d_E(q)+|U|+|R|+|D|.$$

By symmetry of the cut sum, and by the defining threshold of $S'$,

$$\sum_{q\in Q}d_E(q)=\sum_{v\in E}d_Q(v)\le k^2/20.$$

Since $Q\subseteq F$, summing gives

$$2e(F)\ge(.29^2-.05)k^2=.0341k^2.$$

In particular $e(F)\ge20000|F|$ because $|F|\le2k$ and
$k\ge4000000$. Also $F\ne\varnothing$ since $Q\ne\varnothing$.
Repeatedly delete any vertex of degree less than 20000. The inequality
$e(A)\ge20000|A|$ persists, and the last vertex cannot be deleted.
In the remaining minimum-degree core, a greedy extension yields
a path on 20000 distinct vertices. The Lean proof deliberately uses
only the elementary deletion and greedy path lemmas, not a cycle
theorem or even the optimal extremal bound for paths.
See `ResidualPaths.lean`.

### 5. Rooted fresh extensions of arbitrary lengths up to 20000

For any occupied root $x\in H$ and length $1\le h\le20000$, assume
$|U\cap R|+9\le s/50$. If $h\le9$, choose all fresh vertices greedily
from $K$: every vertex of $H$ has at least $.03s$ neighbors in $R$.

Otherwise find a path on 20000 vertices in $F$. Choose a neighbor
$a\in K$ of $x$ and a neighbor $b\in K$ of the first vertex of that
path. Connect $a$ to $b$ by a shortest simple path in $K$, using at
most nine vertices; then append just enough vertices of the path in
$F$ to obtain exactly $h$ fresh vertices. The sets $K$ and $F$ are
disjoint, and both avoid $U$, so the resulting path is simple and
fresh. At most nine reserve vertices are consumed, including both
connector endpoints. This is `fresh_path_residual` in
`ConnectorPaths.lean`.

### 6. Embedding every tree in the remaining regime

Start with a single tree vertex mapped into $R$. Grow a connected
occupied subtree $A$ of $T$. At each step select an outgoing edge and
continue along unoccupied vertices until a path with 20000 new
vertices has been formed, or a genuine original leaf of $T$ has been
reached. The latter assertion uses acyclicity and connectedness of
$A$: any additional neighbor in the occupied subtree would create a
cycle. Each full step decreases $\lfloor(m-|A|)/20000\rfloor$ by one;
each short step removes at least one omitted original leaf. Thus

$$P(A)=\lfloor(m-|A|)/20000\rfloor+
  |\{v\notin A:v\text{ is an original leaf}\}|$$

decreases by at least one per step. Maintain the invariant

$$|U\cap R|+9P(A)\le\lfloor s/50\rfloor.$$

Initially this follows from $m\le k$, $500000(r+6)\le k$,
$s=\lfloor N/25\rfloor$, and $N\ge.9999k$.
Indeed $1+9((m-1)/20000+r)$ is at most about $.000468k$,
whereas $s/50$ is about $.00079992k$; the exact floor inequalities
are verified by Lean. Before any unfinished step the invariant
supplies nine available reserve vertices. Step 5 embeds the new
path at the image of its root, preserving injectivity and every
target edge; the potential decreases enough to pay the cost.
Induction on $m-|A|$ completes the embedding, contradicting the
counterexample. The actual partial embedding and its extension, not
only the counting argument, are checked by `extend_path_copy`
and `residual_tree_embedding`.

### 7. Odd orders

For $n=2k+1$ there are at least $k+1$ vertices of degree at least
$k+1$. Delete one host vertex; at least $k$ of these vertices remain,
each of degree at least $k$. Apply the even-order theorem to the
result and compose its embedding with the inclusion.

## Comparison with the identified Daniel Amigo bound

`DanielComparison.lean` records the previously identified numerical
sufficient condition
$m\le12$ or $m\ge7$ and $8km<4k(k+9)+(m-2)(m-6)$.
Under $m\le k$, Lean proves its inclusion in $3m\le2k+7$ for $k\ge15$,
and strict inclusion witnessed by $m=\lfloor2k/3\rfloor$ for each
$k\ge40$. The new combined theorem retains that earlier bound and
also has a positive linear improvement over two thirds. This is a
comparison of those specific sufficient conditions, not a ranking
of research contributions or a global novelty certification.

## Reproduce the full proof

Use Lean 4.28.0 and Mathlib checkout
`8f9d9cff6bd728b17a24e163c9402775d9e6a365` with its dependencies and
compiled cache. For example:

```sh
git clone https://github.com/leanprover-community/mathlib4.git /path/to/mathlib
git -C /path/to/mathlib checkout 8f9d9cff6bd728b17a24e163c9402775d9e6a365
cd /path/to/mathlib
lake exe cache get
```

From the extracted package, with Lean 4.28.0 on PATH:

```sh
MATHLIB_DIR=/path/to/mathlib ./reproduce.sh
```

The script deletes all local oleans, rebuilds the included
Erdos548 proof and every package-local Lean module from source,
then runs `Audit.lean`. The new proof does not use `native_decide`,
SAT certificates, `sorry`, custom axioms or an explicit mathematical
hypothesis corresponding to Woodall. The old block-cycle and
partition-certificate modules are not included. Mathlib source/cache
is not bundled. The logs are from a local rebuild, not an independent
external referee.

## References and provenance

* Erdős Problem 580: https://www.erdosproblems.com/580.
* Erdős Problem 548: https://www.erdosproblems.com/548.
  The included source `Erdos548_192usd_21h.lean` proves the sharp
  tree-free edge bound used in the reduction; it is compiled from
  source. The original proof header is preserved.
* Y. Zhao, “Proof of the (n/2–n/2–n/2) conjecture for large n,”
  Electronic Journal of Combinatorics 18(1) (2011), #P27.
  https://doi.org/10.37236/514. Background, not an input to the proof.
* Daniel Amigo, “A size bound for the vertex form of Erdős #580,”
  https://github.com/DanielAmigo/erdos580/blob/main/SIZE_BOUND.md
  (blob SHA fe17ee3f2886e144f00bf167a372a80a39b043f3, retrieved
  25 December 2026). Context for the recorded comparison.
* Lean and Mathlib, at the versions specified above. The finite
  sampling argument derives its moment bound internally rather than
  assuming an external concentration theorem.

The prior Woodall-based route is superseded; its cited cycle theorem
is not used in this release. This is a mathematical proof-development
release, dated 25 December 2026, not a peer-review verdict.
