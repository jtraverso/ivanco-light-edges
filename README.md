# Ivančo's theorem on light edges of graphs on orientable surfaces in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

A Lean 4 / Mathlib formalization of J. Ivančo's extension of Kotzig's light edge theorem to
orientable surfaces (*The weight of a graph*, Ann. Discrete Math. 51 (1992) 113–116). The
*weight* of an edge `uv` is `deg u + deg v`.

| Lean (namespace `IvancoTheorem`) | Statement |
|---|---|
| `ivanco` | A graph of minimum degree at least three that embeds in the orientable surface of genus `g` has an edge of weight at most `max (2g + 13) (4g + 7)`. |
| `ivanco_of_le_three` | The same with bound `2g + 13` when `g ≤ 3`. |
| `ivanco_of_three_le` | The same with bound `4g + 7` when `g ≥ 3`. |
| `ivanco_triangleFree_planar` | A planar triangle-free graph of minimum degree at least three has an edge of weight at most `8`. |
| `ivanco_triangleFree` | A triangle-free graph of minimum degree at least three that embeds in the orientable surface of genus `g ≥ 1` has an edge of weight at most `4g + 5`. |

All graphs are finite simple graphs (Mathlib `SimpleGraph` on a `Fintype`). The statements are
those of Theorems 1 and 3 of Jendroľ–Tuhárský, *A Kotzig type theorem for non-orientable
surfaces*, Math. Slovaca 56 (2006) 245–253, where they are quoted from Ivančo's paper (which we
could not access).

## Embeddings

Embeddings are combinatorial: a *rotation system* of `G` is a cyclic order of the darts at every
vertex, and its *Euler defect* `|D| + 2K − c(rot) − c(dartSymm) − c(rot·dartSymm) = E − V − F + 2K`
is twice the total genus of the cellular embeddings of the components. `G` embeds in the
orientable surface of genus `g` (`EmbedsInOrientableSurface G g`) if some rotation system has
Euler defect at most `2g`. The definitions up to `IsRotationSystem` are those of the registered
entries [Kuratowski's theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-15-000018&version=1)
and [Kotzig's theorem on light edges](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-01-000023&version=1)
(for `g = 0` the condition is exactly their `IsPlanar`). The rotation principle and the theorem of
Battle–Harary–Kodama–Youngs (the genus of a graph is the sum of the genera of its components),
which connect this to topological embeddings, are classical and not formalized.

## The proof

For `g = 0` the theorem is Kotzig's theorem, used from the pinned dependency
[`jtraverso/kotzig-light-edges`](https://github.com/jtraverso/kotzig-light-edges) @ `ccf55b1`.
For `g ≥ 1` the proof is a discharging argument on the rotation system, written for this entry
(it is not the argument of Ivančo or of Jendroľ–Tuhárský, which triangulate the map and count
edges by degree pairs):

- every dart gets `(1 − 6/deg(tail)) + (2 − 6/|face|)`; the total is `6·eulerDefect − 12K ≤ 12g − 12`
  (`Ivanco.sum_dart_charge`, Euler's formula for any genus);
- assume every edge has weight at least `n = max(2g+13, 4g+7) + 1`; a face of length at least four
  gives `1` to each of its corners at a vertex of degree at most five (at most half its corners);
  a small vertex of degree `d` receives `(6 − d)/d` at each corner on a triangle, half from each of
  the two other corners of the triangle; faces and small vertices end nonnegative;
- if some vertex has degree at most five, the `N ≥ 3` vertices adjacent to such vertices
  (*hubs*) each pay at most `τ/2` per corner, only at corners next to another hub; each ends with
  at least `max(n − 8 − N, (n − 15)/2)`, and `N` of them exceed `12g − 12`
  (`Ivanco.hubs_beat_euler`);
- otherwise all degrees are at least six and the neighbours of a vertex of minimum degree `d`
  carry at least `d·(max(n − d, d) − 6) > 12g − 12` (`Ivanco.nbrs_beat_euler`).

The triangle-free statements use the charge `(1 − 4/deg) + (1 − 4/|face|)` (two thirds of the
above), faces of length at least four, and vertices of degree three taking `1/3` per dart.

## Files

- [`IvancoChallenge.lean`](IvancoChallenge.lean): the definitions and the five statements; it
  imports only Mathlib.
- [`IvancoSolution.lean`](IvancoSolution.lean): the same definitions, the bridge to the
  Kuratowski library (`rfl` and field by field) and the five theorems.
- `Ivanco/Map.lean` (faces of a rotation system of any genus, Euler's formula in charge form),
  `Ivanco/Discharging.lean`, `Ivanco/Arith.lean`, `Ivanco/Main.lean`,
  `Ivanco/TriangleFree.lean`.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml).

## Not included

The sharpness of the bounds (constructions from genus embeddings of complete and complete
bipartite graphs, Ringel), and the correspondence between rotation systems and topological
embeddings.

## Checks

Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`:

```
lake exe cache get
lake build
```

No `sorry`; `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound` for the five
theorems; the elaborated statements and definitions of `IvancoChallenge.lean` and
`IvancoSolution.lean` are identical (`pp.all`).

The Lean development is AI-written under the author's direction (see `formalization.yaml`).
