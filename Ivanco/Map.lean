/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Kotzig.Counting
public import LeanPool.K5MinorFreeChoosability.Planar.Embedding

/-!
# Faces of a rotation system of arbitrary genus

Let `σ` be a rotation system of a finite simple graph `G` (in the sense of
`LeanPool.K5MinorFreeChoosability.IsRotationSystem`), with no condition on its Euler defect.
Its faces are the cycles of `faceMap σ = σ * dartSymm G`, i.e. `d ↦ σ d.symm`.

* `faceMap_fst`: the face successor of `d` leaves from the head of `d`;
* `three_le_faceLen`: with minimum degree at least two every face has length at least three;
* `faceMap_three`: a face of length three closes up after three steps;
* `sum_dart_charge`: **Euler's formula** in charge form, valid in every genus:
  `∑_d ((1 - 6 / deg (tail d)) + (2 - 6 / |face d|)) = 6 · eulerDefect - 12 K`, where the
  Euler defect is twice the total genus and `K` is the number of components.
-/

@[expose] public section

namespace Ivanco

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The face permutation `d ↦ σ (d.symm)` of a rotation `σ`. -/
def faceMap (σ : Perm G.Dart) : Perm G.Dart := σ * dartSymm G

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem faceMap_apply (σ : Perm G.Dart) (d : G.Dart) : faceMap σ d = σ d.symm := rfl

/-- The length of the face (cycle of `faceMap σ`) through `d`. -/
noncomputable def faceLen (σ : Perm G.Dart) (d : G.Dart) : ℕ :=
  (cls (SameCycle.setoid (faceMap σ)) d).card

variable {σ : Perm G.Dart}

omit [DecidableEq V] in
theorem faceLen_faceMap (d : G.Dart) : faceLen σ (faceMap σ d) = faceLen σ d := by
  unfold faceLen
  rw [cls_eq (s := SameCycle.setoid (faceMap σ)) (SameCycle.refl (faceMap σ) d |>.trans
    (sameCycle_apply_right.2 (SameCycle.refl _ _)))]

omit [DecidableEq V] in
theorem faceLen_eq_of_mem {d e : G.Dart} (h : e ∈ cls (SameCycle.setoid (faceMap σ)) d) :
    faceLen σ e = (cls (SameCycle.setoid (faceMap σ)) d).card := by
  unfold faceLen
  rw [cls_eq (mem_cls.1 h)]

variable (hσ : IsRotationSystem G σ)
include hσ

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem faceMap_fst (d : G.Dart) : (faceMap σ d).fst = d.snd :=
  (hσ.fst_apply d.symm).trans rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem sameCycle_iff_fst {d e : G.Dart} : SameCycle σ d e ↔ d.fst = e.fst := by
  refine ⟨fun h => ?_, hσ.sameCycle d e⟩
  have key := sameCycle_of_step (Setoid.ker (fun d : G.Dart => d.fst))
    (fun z => (hσ.fst_apply z).symm) h
  exact key

theorem card_cls_eq_degree (d : G.Dart) :
    (cls (SameCycle.setoid σ) d).card = G.degree d.fst := by
  rw [← G.dart_fst_fiber_card_eq_degree d.fst]
  congr 1
  ext e
  simp only [mem_cls, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (sameCycle_iff_fst hσ).trans eq_comm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem faceMap_ne (d : G.Dart) : faceMap σ d ≠ d := fun h =>
  d.adj.ne ((h ▸ faceMap_fst hσ d).symm ▸ rfl : d.fst = d.snd)

/-- If `σ` fixes a dart, its tail has degree one. -/
theorem degree_le_one_of_fixed {z : G.Dart} (hz : σ z = z) : G.degree z.fst ≤ 1 := by
  rw [← card_cls_eq_degree hσ z]
  refine Finset.card_le_one.2 (fun a ha b hb => ?_)
  have ha' := (mem_cls.1 ha).eq_of_left hz
  have hb' := (mem_cls.1 hb).eq_of_left hz
  rw [← ha', ← hb']

theorem faceMap_faceMap_ne (hδ : ∀ v, 2 ≤ G.degree v) (d : G.Dart) :
    faceMap σ (faceMap σ d) ≠ d := by
  intro h
  have h1 : (faceMap σ d).fst = d.snd := faceMap_fst hσ d
  have h2 : (faceMap σ d).snd = d.fst := by
    have := faceMap_fst hσ (faceMap σ d)
    rw [h] at this
    exact this.symm
  have hsymm : faceMap σ d = d.symm := (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext h1 h2)
  have hfix : σ d.symm = d.symm := hsymm
  have h3 : G.degree d.snd ≤ 1 := degree_le_one_of_fixed hσ hfix
  have := hδ d.snd
  omega

theorem three_le_faceLen (hδ : ∀ v, 2 ≤ G.degree v) (d : G.Dart) : 3 ≤ faceLen σ d := by
  by_contra hlt
  obtain ⟨m, hm0, hm3, hm⟩ := exists_pow_eq_self (faceMap σ) d (n := 3)
    (by unfold faceLen at hlt; omega)
  interval_cases m
  · exact faceMap_ne hσ d (by simpa using hm)
  · exact faceMap_faceMap_ne hσ hδ d (by simpa [pow_two] using hm)

theorem faceMap_three (hδ : ∀ v, 2 ≤ G.degree v) {d : G.Dart} (h : faceLen σ d = 3) :
    faceMap σ (faceMap σ (faceMap σ d)) = d := by
  obtain ⟨m, hm0, hm4, hm⟩ := exists_pow_eq_self (faceMap σ) d (n := 4)
    (by unfold faceLen at h; omega)
  interval_cases m
  · exact absurd (by simpa using hm) (faceMap_ne hσ d)
  · exact absurd (by simpa [pow_two] using hm) (faceMap_faceMap_ne hσ hδ d)
  · simpa [pow_three] using hm

/-- In a face of length three the two neighbours of the head of `d` along the face are
adjacent. -/
theorem adj_of_faceLen_three (hδ : ∀ v, 2 ≤ G.degree v) {d : G.Dart} (h : faceLen σ d = 3) :
    G.Adj (faceMap σ d).snd d.fst := by
  have e := (faceMap σ (faceMap σ d)).adj
  rw [faceMap_fst hσ (faceMap σ d)] at e
  have h2 := faceMap_fst hσ (faceMap σ (faceMap σ d))
  rw [faceMap_three hσ hδ h] at h2
  rw [← h2] at e
  exact e

/-- **Euler's formula** in charge form, for a rotation system of any genus. -/
theorem sum_dart_charge :
    ∑ d : G.Dart, ((1 - 6 / (G.degree d.fst : ℚ)) + (2 - 6 / (faceLen σ d : ℚ))) =
      6 * (eulerDefect σ (dartSymm G) : ℚ) - 12 * numComponents σ (dartSymm G) := by
  have hV : ∑ d : G.Dart, (1 : ℚ) / G.degree d.fst = cycleCount σ := by
    rw [show cycleCount σ = numClasses (SameCycle.setoid σ) from rfl,
      ← sum_inv_card_cls (SameCycle.setoid σ)]
    exact Finset.sum_congr rfl (fun d _ => by rw [card_cls_eq_degree hσ d])
  have hF : ∑ d : G.Dart, (1 : ℚ) / faceLen σ d = cycleCount (faceMap σ) :=
    sum_inv_card_cls (SameCycle.setoid (faceMap σ))
  have hD : (Nat.card G.Dart : ℚ) = 2 * cycleCount (dartSymm G) := by
    exact_mod_cast card_dart_eq_two_mul G
  have hrw : ∀ d : G.Dart, ((1 - 6 / (G.degree d.fst : ℚ)) + (2 - 6 / (faceLen σ d : ℚ))) =
      3 - 6 * (1 / (G.degree d.fst : ℚ)) - 6 * (1 / (faceLen σ d : ℚ)) := fun d => by ring
  rw [Finset.sum_congr rfl (fun d _ => hrw d), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hV, hF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, hD]
  unfold eulerDefect
  push_cast
  rw [hD]
  unfold faceMap
  ring

end Ivanco
