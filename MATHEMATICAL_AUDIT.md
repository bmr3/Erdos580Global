# Mathematical and reference audit — 24 December 2026

This is an internal author-side audit, not independent peer review. The
revision changes the exposition, citations, README and release packaging;
the six Lean sources and the kernel replay script are unchanged.

## Pass 1 — independent mathematical derivations

The following checks were performed against the mathematical manuscript.

- Tree counts: summing degrees on the connector class gives
  `2b+h=a+b-1`. Hence `2b+h+1≤k`. Suppressing degree-two connectors
  produces a simple forest; duplicated edges would lift to a four-cycle.
- Mixed Hall: a subfamily of triples alone has size at most `h`; one
  full-size pair list supplies at least `b` columns; all other
  subfamilies containing a pair have at most `b-m≤w` lists. Thus every
  subfamily satisfies Hall. The empty subfamily is automatic.
- Deficit: a deficient subfamily with union `Z` has at least one pair,
  `|Z|≤b-1` and `|E(J)|+h≥w+1`. If two edges share the middle
  vertex `v`, their endpoint lists have union contained in the union
  of `Z` and the complement of the list of `v`. Their intersection
  has size at least `2k-3D-|Z|≥b` by `3D≤k` and `2b≤k`.
- Switching: contraction of matching edges preserves the forest
  property; a bipartition colours each matched edge monochromatically
  and every nonmatching edge bichromatically. By maximality, every
  nonmatching edge has at least one matched endpoint. An edge with
  exactly one matched endpoint is repaired by the all-edge switch and
  by one colour switch. With two matched endpoints it is repaired by
  both colour switches. Each of these repairs yields a genuinely
  distinct distance-two pair. Thus the sum of the three repair counts
  is at least twice the number of nonmatching edges.
- Numerical prerequisites when `m>0`: `w+m=b`,
  `2m≤b`, and `k-2m≥a`. The last follows from `a+b≤k`.
  Furthermore `h≤4D-k`, `h≤k-3D`, and
  `2a≤k+h+1`. Therefore
  `2(w+1)-a-2h≥(3k-8D-5h+3)/2`. For `7D≤2k` this
  is at least `(8k-28D+3)/2>0`, otherwise at least
  `(7D-2k+3)/2>0`.
- Large matching: either the graph of strong row pairs has a matching
  of size `m`, giving an embedding of the required disjoint edges,
  or the complement of the endpoints of its maximum matching is an
  independent set of size at least `a`. A deficient forest in that
  latter case has to be a matching, contradicting the preceding
  strict inequality.
- Small matching: `|M|≤ν` for a matching in the deficient subforest,
  so `3m+2|M|≤2(w+1-h)≤2|E(J)|`. The switching and Hall
  lemmas apply after the row permutation; triple lower bounds remain
  valid for every row placement.
- Uniform and order-sensitive bounds: for `ν<m`,
  `3m+2ν+2h≤5m+2h-2`. When `m>0`, the desired
  bound `5m+2h-2≤2(w+1)` is exactly
  `5b+2h+14D≤7k+4`. The uniform alternative implies this since
  `2(7w+4-5b-2h)≥9k-28D+h+13`. The 25/78 corollary
  follows from `28·25≤9·78` and `3·25+3=78`.
- Odd host: removing an unselected vertex preserves the chosen high
  set and its internal degrees, reducing each high degree by at most
  one. Leaf restoration: if a core copy uses `t` vertices, every
  prospective leaf parent has at least `k-t` unused neighbours.
  This is at least the number of added leaves; Hall extends the copy
  without changing any old image.

No mathematical counterexample or missing implication was identified
in these proofs. This statement is not a guarantee of acceptance by
an independent referee.

### Infinite separating family and historical comparator

For `q≥1`, the path with three added leaves at each of its `39q`
vertices has `156q` vertices and `156q-1` edges. Its once-subdivision
has `312q-1` vertices. The path centres give a vertex cover of
size `39q` and the disjoint edges to one leaf per centre realize a
matching of exactly that size. The only leaves are the `117q`
attached leaves; their distance between the two ends of the path
is `2(39q+1)`. In the earlier draft, the compact core deletes only
two-edge pendant arms; all path centres have suppressed degree at
least two and therefore must be retained.

For the special case with no exceptional connectors (the earlier
notation is `h=e=p=0`) and positive deficit, the earlier Reserve-row
repair theorem required one of:

- `ν≥m` and `2(w+1)>a`;
- `b+t+m-2<k-D` for a compact core with `t` retained row vertices.

When `ν<m`, the earlier coarse sufficient test was
`4b≤4k-7D`. For this family `ν=39q<44q-1=m`,
`4b=624q-4>548q`, and
`b+t+m-2≥239q-4>212q=k-D`. The new theorem applies because
`28D≤9k` and `3D≤k`. This demonstrates a strict improvement
over the named earlier sufficient conditions, not a separation from
all other published results. The Lean declaration verifies the
arithmetic; the construction and its graph parameters are proved
in prose above and in the manuscript.

## Pass 2 — correspondence with Lean

The exact declarations and hypotheses were checked against all six
source modules. See the 16-declaration map in the README.

- The abstract matching-sensitive theorem assumes a decreasing parent rank
  and finite row and column types; it returns a row injection and an
  injective mixed column assignment. The rooted tree translation and the
  numerical graph theorem are formalized; there is no separate literal
  graph wrapper exposing the stronger matching-dependent hypothesis.
- `mixed_tree_high_degree_union` and `mixed_tree_odd_order` return
  actual `SimpleGraph.Copy` witnesses. The combined theorem
  `mixed_tree_with_leaves` includes both host parities, the total target
  order and the specified placement of the two core classes.
- `mixed_tree_25_78` assumes, rather than deduces, the bound on the
  induced degree of the selected host set; it also assumes `26h≤k`.
- The older IP and IQ arm-assignment declarations are included, but
  there is no certification of the entire earlier IQ manuscript.
- The separation example's Lean theorem is a universal arithmetic
  statement, not a formal construction of the example tree.
- The six project sources are unchanged from the preceding release.
  The replay script checks each module from source and the reported
  axioms of all 16 declarations, not a finite set of instances.

## Pass 3 — bibliography, provenance and reproducibility

The proof uses ordinary Hall's theorem and elementary counting/forest
arguments. The comparison literature is not needed for the logical proof.

| Reference | Role and provenance |
|---|---|
| Thomas Bloom, [Erdős Problems #580](https://www.erdosproblems.com/580) | Problem identification, vertex formulation cross-checked against the formal-conjectures statement and Chung survey. |
| Erdős–Füredi–Loebl–Sós, *Discrepancy of trees*, Studia Sci. Math. Hungar. 30 (1995), 47–57; Chung, *Open problems of Paul Erdős in graph theory*, J. Graph Theory 25 (1997), 3–36, Problem (69) | Historical context, bibliographic details cross-checked using the literature. |
| Yi Zhao, [DOI 10.37236/514](https://doi.org/10.37236/514) | The known stronger asymptotic theorem; not invoked in the proof. |
| Philip Hall, [DOI 10.1112/jlms/s1-10.37.26](https://doi.org/10.1112/jlms/s1-10.37.26) | Marriage theorem, used directly and now cited at its first application. |
| Mingchang Liu, [2612.05425](https://hexagonmath.org/abs/2612.05425), [2612.05424](https://hexagonmath.org/abs/2612.05424), both v1 | Local copies of the list-placement and leaf-count preprints were consulted. The online entries could not be revalidated in this review. Only the stated comparisons are claimed; neither preprint is invoked as a premise. |
| B. Marquez Rivera, *Linear Hall repair and ramified tree embeddings in median-degree graphs*, revised unpublished working draft, 24 December 2026 | Historical comparison, specifically Compact core lemma / Reserve-row repair theorem / 25/78 and 1/3 corollary. Its relevant sufficient tests are transcribed above; the present proof is independent of that draft. |
| de Moura–Ullrich, [DOI 10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37); The mathlib Community, [DOI 10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824) | Formalization software and library. Exact Lean and Mathlib versions are pinned. |

Related submission [eevss3](https://erdosproblemaday.com/submission/eevss3):
the page was not accessible in this audit; no result in it is used as a
premise and no priority or strength claim is made relative to it.

The PDF source is independently buildable with LaTeX. The reproducibility
archive includes the same audited source, PDF, script and checksums as the
repository. The recorded logs identify the original successful replay;
their byte hashes can change on a fresh replay as log paths change.
