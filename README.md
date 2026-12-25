# Global580 — structural tree-embedding results

## Latest result: unconditional strict two-thirds bound (25 December 2026)

Let `G` be a finite simple graph on `n` vertices with at least `ceil(n/2)` vertices of degree at least `ceil(n/2)`. Put `k = floor(n/2)`. For every integer `m ≥ 1` with

$$1500000m \le 1000001k,$$

`G` contains every tree of order `m` (an injective adjacency-preserving copy). Equivalently, the coefficient is `2/3 + 1/1500000`. This theorem holds at every finite order, for both parities, without any further host or tree hypothesis. **The full conjecture, which asks for all `m ≤ k`, is not claimed.**

- [Complete mathematical proof and reproduction instructions](Strict580_unconditional/README.md)
- [Formal statement and proof](Strict580_unconditional/Erdos580/StrictUnconditional.lean): `Erdos580.median_tree_all_orders_strict_literal`
- [LaTeX manuscript](Strict580_unconditional/manuscript.tex)
- [Reproduction script](Strict580_unconditional/reproduce.sh) · [Recorded clean rebuild](Strict580_unconditional/rebuild.log) · [Axiom audit](Strict580_unconditional/logs/Audit.log)
- [Standalone reproducibility ZIP](release/Global580_StrictBound_Unconditional.zip)

The proof replaces the earlier Woodall-dependent block-cycle route with a robust connected reservoir, residual-density paths and tree-path assembly. The previous mathematical hypothesis corresponding to Woodall is **eliminated**, not merely assumed. Lean 4.28.0 checks the entire dependency chain, including the bundled tree-free edge-bound proof, with Mathlib pinned to the revision documented in the package. The recorded local clean rebuild completed successfully. Its final declaration uses only `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx`, `native_decide` or custom axioms. No independent referee or novelty certification is claimed. The manuscript is provided as LaTeX source; a compiled PDF of this new result is not yet included.

To reproduce this new result, follow its own README and run its own script inside `Strict580_unconditional/`. The previous root-level reproduction script continues to check the earlier matching-switch result below.

---

# Simultaneous matching-switch repair — Global580

**An all-order, conditional tree-embedding theorem for Erdős problem 580.**
Research checkpoint and audited manuscript revision, 24 December 2026.

- [Mathematical manuscript (PDF)](Global580_Simultaneous_Hall_Repair.pdf)
- [LaTeX source](Global580_Simultaneous_Hall_Repair.tex)
- [Mathematical audit and reference provenance](MATHEMATICAL_AUDIT.md)
- [Complete reproducibility archive (ZIP)](release/Global580_Simultaneous_Hall_Repair_Lean.zip)
- [Reproduction instructions](REPRODUCING.md) · [Recorded axiom audit](logs/axioms.log)

No Target35 dependency, SAT certificate, enumeration of graph instances, or
bound on the order of the host is used.

## 1. The exact graph theorem verified in Lean

Let `k,D` be nonnegative integers and `ε ∈ {0,1}`. Suppose:

1. `G` is a finite simple graph on `2k+ε` vertices.
2. A **specified** subset `X ⊆ V(G)` has exactly `k` vertices, every one with
   degree at least `k+ε` in `G`.
3. Every vertex of `X` has at most `D` neighbours in `X`
   (equivalently, the induced graph `G[X]` has maximum degree at most `D`).
4. `T₀` is a finite tree with bipartition `A,B`, `A` nonempty.
   Every vertex of `B` has degree 2 or 3 in `T₀`. Write
   `a=|A|, b=|B|, h=#{v∈B : deg_T₀(v)=3}`. In particular,
   `a=b+h+1`.
5. The target tree `T` is obtained by attaching any finite set `J` of new
   leaves to vertices of `A` (possibly none). Its total order satisfies
   `a+b+|J| ≤ k`.
6. The following numerical hypotheses hold:

$$
3D+h\le k,\qquad
\left(28D\le9k\quad\text{or}\quad5b+2h+14D\le7k+4\right).
$$

**Conclusion:** There is a copy of `T` in `G` mapping the core class `A`
into `X` and the core class `B` into its complement.
The new leaves need not lie outside `X`. A copy is an injective
adjacency-preserving map, not necessarily an induced embedding.

The literal combined Lean declaration is
[`Global580.mixed_tree_with_leaves`](Global580Consequences.lean).
It returns an instance of `SimpleGraph.Copy` of the specified tree: this
is not just an inequality or a decision-procedure result. The intermediate
even and odd graph theorems are
[`mixed_tree_high_degree_union`](Global580MixedGraph.lean)
and [`mixed_tree_odd_order`](Global580Consequences.lean).

### Combination with the previous 25k/78 bound

[`mixed_tree_25_78`](Global580Consequences.lean) verifies the core theorem
for even host order under the more familiar sufficient inequalities

$$
78D\le25k,\qquad 26h\le k.
$$

They imply both `28D ≤ 9k` and `3D+h ≤ k`. In particular, for a
once-subdivision (`h=0`) there is **no matching-number restriction** in
this regime. More generally, the uniform threshold is `D ≤ 9k/28`
subject to `3D+h ≤ k`; the order-sensitive alternative gives more cases
when that density threshold is exceeded, up to `D=k/3` when `h=0`.

For `D=k/3` and `h=0`, the order condition reduces to
`b ≤ (7k+12)/15`. These conclusions concern the selected host set and
the specified target class, not all trees in an arbitrary median-degree host.

## 2. The stronger matching-sensitive list theorem

Let `L,U` be row and column label sets of cardinality `k`. Every row
has a list `C(x) ⊆ U` with `|C(x)| ≥ k-D`. Use the tree core
described above with `a+b ≤ k`. Suppress the degree-two connectors,
and omit degree-three connectors, obtaining a simple forest `F` on `A`.
Let `ν` denote its maximum matching size, and define

$$
w=k-2D,\qquad m=\max(0,b-w).
$$

Under `3D+h ≤ k`, an injective list placement exists whenever **at least
one** of the following holds:

$$
m=0,\qquad \nu\ge m,\qquad
3m+2\nu+2h\le2(w+1).
$$

Precisely, the row placement is an injection of `A` into `L`, and all
`b` connectors have distinct column representatives in `U`, each lying
in the intersection of all of its incident row lists.

[`mixed_repair_criterion`](Global580MixedHall.lean) proves a slightly
more abstract statement. Its pair connectors are indexed by
`E : Finset A` with parent map `p : A → A` and a strictly decreasing
natural-number rank along each indexed edge; its triple connectors have
type `H` and three row indices each. It assumes
`|A|=b+h+1`, `|H|=h`, `|E|+h=b`, `|A|+b≤k`,
`3D+h≤k`, and the row list lower bound.
The matching hypothesis is expressed for every maximum matching `M`
in the indexed forest: if `|M| < m`, then
`3m+2|M|+2h ≤ 2(w+1)`. It is vacuous when `m=0` or `ν≥m`.
Natural subtraction in Lean is truncated. The return value is a row
embedding and an injective column assignment indexed by the disjoint sum
of pair and triple connectors.

The manuscript explains the rooted-tree-to-indexed-forest translation.
The stronger criterion is kernel-checked at the list level; the literal
graph wrappers expose the two numerical sufficient conditions of Section 1,
not a separate graph hypothesis involving the matching number.

## 3. What the simultaneous-switch argument proves

If a row placement fails Hall's condition, the offending list family yields
a forest of pair connectors `J` with

$$
|E(J)|+h\ge w+1.
$$

Any distinct vertices joined by a two-edge path in `J` have row lists
with at least `b` common columns. For a maximum matching `M` of `J`,
the new switching lemma gives a permutation `σ` of the vertices so that
at least

$$
\left\lceil\frac{2(|E(J)|-|M|)}3\right\rceil
$$

edges have endpoints mapped to distance two in the original forest.
Lean states the equivalent integer implication:
if `3m+2|M|≤2|E(J)|`, such a permutation repairs at least `m` edges.

The proof uses the three simultaneous matching switches: all matched
edges, the colour-0 matched edges, and the colour-1 matched edges. A
proper colouring of the contracted forest guarantees that each nonmatching
edge is repaired by at least two of the three choices. Mixed Hall then
handles both pair and triple connectors together. This bypasses the
previous compact-core/reserve-row bottleneck.

## 4. Formal declaration map (16 audited declarations)

All names below are in namespace `Global580`; the linked Lean files contain
the full statements, including every hypothesis.

| Declaration | Mathematical content |
|---|---|
| [`linear_repair`](Global580LinearRepair.lean) | Earlier IP: prescribed row set, pair-list repair under `|U|+a≤2k`, `2a≤k+1`, `16D≤a+8`, list sizes at least `k-D`, and the stated parent-map conditions (no loops or reciprocal nonroot edges). Returns a row permutation and distinct representatives. |
| [`subdivision_high_degree`](Global580LinearRepair.lean) | Earlier literal IP: once-subdivision of a tree on `a` vertices in a host of order at most `2k`, using exactly a specified high set of size `a` under the IP inequalities. |
| [`arm_hall`](Global580ArmHall.lean) | Earlier IQ arm-assignment lemma, a two-stage Hall matching; not the full IQ theorem. See below. |
| [`two_thirds_repair`](Global580CutRepair.lean) | Simultaneous forest switch: the integer form of the two-thirds guarantee above. |
| [`mixed_hall`](Global580MixedHall.lean) | If at least `m` pair lists have size at least `b`, all pair lists size at least `w`, and triple lists size at least `h`, with `b≤w+m` and the stated cardinalities, every Hall inequality holds. Hall is then used to obtain an injection. |
| [`mixed_deficit`](Global580MixedHall.lean) | Failure of Hall yields an indexed edge subset `J` with `w+1≤|J|+h`; all its distinct distance-two pairs have at least `b` common columns. |
| [`mixed_repair_criterion`](Global580MixedHall.lean) | Matching-sensitive list theorem of Section 2. |
| [`mixed_repair_order`](Global580MixedHall.lean) | List theorem with the sufficient order bound `5b+2h+14D≤7k+4`. |
| [`mixed_repair`](Global580MixedHall.lean) | List theorem with the uniform bound `28D≤9k`. |
| [`parent_orientation`](Global580MixedGraph.lean) | Rooted tree parent map: each nonroot parent is adjacent and one unit closer to the root; every edge is a parent edge. |
| [`mixed_tree_high_degree_union`](Global580MixedGraph.lean) | Literal even-order graph theorem with the numerical disjunction, core only. |
| [`mixed_tree_25_78`](Global580Consequences.lean) | Literal even-order 25/78 corollary, core only. |
| [`mixed_tree_odd_order`](Global580Consequences.lean) | Literal odd-order graph theorem with degree threshold `k+1`, core only. |
| [`restore_leaves`](Global580Consequences.lean) | Extends a given core copy to new leaves attached to high-degree parent vertices; preserves every core image and respects total target order at most `k`. |
| [`mixed_tree_with_leaves`](Global580Consequences.lean) | Combined both-parity theorem including simultaneous restoration of all such leaves (Section 1). |
| [`residual_example_arithmetic`](Global580Consequences.lean) | Exact integer inequalities of the infinite separating example, for every natural `q≥1`. The underlying tree construction and matching-number computation are mathematical proofs in the manuscript, not separate Lean declarations. |

The earlier IQ arm lemma takes `N` arms, at least `N` available rows,
column lists `C_i` and row-neighbour lists `N_u`. For any arm `i`
and free row `x`, at least `N-m` columns in `C_i` are adjacent to
`x` (with subtraction truncated at zero); every `C_i` has at least
`N` columns with at least `m` row neighbours. Lean proves that all arms
receive distinct columns and distinct rows with the required incidences.
This lemma and the original IP are included for provenance; the new
mixed-Hall theorem does not certify the entire historical IQ manuscript.

## 5. A strict improvement over the previous reserve-row test

For each integer `q≥1`, take a path on `39q` vertices, attach three
leaves to each, and subdivide every edge once. The manuscript proves
that the resulting tree has parameters
`k=312q, D=100q, a=156q, b=156q−1, h=0, ν=39q`,
and `m=44q−1`. The old large-matching and compact-core sufficient
tests both fail, as does their coarser order bound. The new uniform
criterion guarantees an embedding of this tree in every host satisfying
the stated high-set assumptions. Lean checks the parameter arithmetic,
not the graph construction. This is a strict enlargement of the earlier
sufficient tests, not a proof of novelty against every other result.

## 6. Reproduce the kernel proof

Install Lean 4.28.0 through elan. The required Mathlib revision is
[`8f9d9cff6bd728b17a24e163c9402775d9e6a365`](https://github.com/leanprover-community/mathlib4/commit/8f9d9cff6bd728b17a24e163c9402775d9e6a365).

```sh
sha256sum -c SHA256SUMS
bash reproduce.sh
```

See [REPRODUCING.md](REPRODUCING.md) for fresh checkout and local cached
replay options. The script compiles all six local modules from source in a
fresh temporary directory, and audits the exact axiom output for the 16
theorems. The recorded local replay used the pinned revision and an
already downloaded Mathlib cache. It does not reuse precompiled project
modules. The successful result is:

```text
PASS: 16 declarations audited; no nonstandard axioms, no proof escapes; all six modules checked from source.
```

Each audited declaration uses only `propext`, `Classical.choice`
and `Quot.sound`. No `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, user-added axiom, or `native_decide`.
The recorded replay and axiom logs are included; Mathlib is a pinned
external dependency.

## 7. Scope, references and outstanding limitations

Erdős 580 asks for **every** tree of order `floor(n/2)` under the
median-degree hypothesis alone. This package does **not** prove:

- that every hypothetical counterexample admits a specified high set with
  the required induced maximum degree (including the 25/78 threshold);
- arbitrary degree-four or higher connectors or all triple counts;
- the full earlier general IQ claim, or the complete original problem;
- priority over every other proof in the literature.

The paper is independent of Target35. It cites the original conjecture
literature and Zhao's asymptotic result, Hall's theorem, the two Liu
preprints consulted for comparison, the earlier unpublished reserve-row
draft, Lean 4 and Mathlib. See the bibliography and the [audit](MATHEMATICAL_AUDIT.md)
for source provenance. The Liu preprints were rechecked from local copies;
their online entries could not be revalidated in this review. The related
[Erdős Problem a Day submission eevss3](https://erdosproblemaday.com/submission/eevss3)
is not used as a proof dependency, and no comparison of priority or
strength against that submission is asserted without verifying its text.

No independent peer review or priority confirmation is claimed.
