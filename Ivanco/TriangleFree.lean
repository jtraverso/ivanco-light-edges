/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Ivanco.Map

/-!
# Light edges in triangle-free graphs on orientable surfaces

`light_edge_triangleFree`: a finite simple triangle-free graph of minimum degree at least three
with a rotation system of Euler defect at most `2 g` has an edge of weight at most `8` if
`g = 0` and at most `4 g + 5` if `g ≥ 1` (`triangleFreeBound`).

Every face of such a map has length at least four (`four_le_faceLen`). Give each dart the charge
`(1 - 4 / deg (tail)) + (1 - 4 / |face|)`, two thirds of the charge of `sum_dart_charge`, so of
total `4 · eulerDefect - 8 K ≤ 8 g - 8`; face terms are nonnegative. Each vertex of degree three
takes `1 / 3` through each of its darts. If every edge has weight at least `n`, vertices of
degree three end at `0` and a vertex of degree `k ≥ 4` ends with at least `2 k / 3 - 4`, or
`k - 4` if it has no neighbour of degree three. For `g = 0` (`n = 9`) everything is
nonnegative, contradicting `-8 K < 0`. For `g ≥ 1` (`n = 4 g + 6`) the three neighbours of a
vertex of degree three carry at least `8 g - 6`, and otherwise the neighbours of a vertex of
minimum degree `d ≥ 4` carry at least `d (2 g - 1) ≥ 8 g - 4`.
-/

@[expose] public section

namespace Ivanco

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The bound for triangle-free graphs: `8` in the plane and `4 g + 5` in genus `g ≥ 1`. -/
def triangleFreeBound (g : ℕ) : ℕ := if g = 0 then 8 else 4 * g + 5

/-- What a vertex of degree three takes through each of its darts. -/
noncomputable def takeThree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℚ :=
  if G.degree v = 3 then 1 / 3 else 0

/-- The final charge of a vertex in the triangle-free discharging. -/
noncomputable def tfCharge (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℚ :=
  ∑ x ∈ Finset.univ.filter (fun x : G.Dart => x.fst = v),
    ((1 - 4 / (G.degree x.fst : ℚ)) + takeThree G x.fst - takeThree G x.snd)

omit [DecidableEq V] in
theorem takeThree_nonneg (v : V) : 0 ≤ takeThree G v := by
  unfold takeThree
  split_ifs <;> norm_num

theorem four_le_faceLen {σ : Perm G.Dart} (hσ : IsRotationSystem G σ)
    (hδ : ∀ v, 2 ≤ G.degree v) (hG : G.CliqueFree 3) (x : G.Dart) : 4 ≤ faceLen σ x := by
  have h3 := three_le_faceLen hσ hδ x
  by_contra h
  have hℓ : faceLen σ x = 3 := by omega
  have hca := adj_of_faceLen_three hσ hδ hℓ
  have hbc := (faceMap σ x).adj
  rw [faceMap_fst hσ] at hbc
  exact hG {x.fst, x.snd, (faceMap σ x).snd}
    (SimpleGraph.is3Clique_triple_iff.2 ⟨x.adj, hca.symm, hbc⟩)

theorem tfCharge_eq {v : V} (hpos : 0 < G.degree v) :
    tfCharge G v = (G.degree v - 4) + G.degree v * takeThree G v -
      ∑ x ∈ Finset.univ.filter (fun x : G.Dart => x.fst = v), takeThree G x.snd := by
  unfold tfCharge
  have hF : ∀ x ∈ Finset.univ.filter (fun x : G.Dart => x.fst = v), x.fst = v :=
    fun x hx => (Finset.mem_filter.1 hx).2
  have hA : ∑ x ∈ Finset.univ.filter (fun x : G.Dart => x.fst = v),
      (1 - 4 / (G.degree x.fst : ℚ)) =
        ∑ x ∈ Finset.univ.filter (fun x : G.Dart => x.fst = v), (1 - 4 / (G.degree v : ℚ)) :=
    Finset.sum_congr rfl (fun x hx => by rw [hF x hx])
  have hB : ∑ x ∈ Finset.univ.filter (fun x : G.Dart => x.fst = v), takeThree G x.fst =
      ∑ x ∈ Finset.univ.filter (fun x : G.Dart => x.fst = v), takeThree G v :=
    Finset.sum_congr rfl (fun x hx => by rw [hF x hx])
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, hB,
    Finset.sum_const, Finset.sum_const, G.dart_fst_fiber_card_eq_degree, nsmul_eq_mul,
    nsmul_eq_mul]
  have hq : (0 : ℚ) < G.degree v := by exact_mod_cast hpos
  have hmul : (G.degree v : ℚ) * (1 - 4 / (G.degree v : ℚ)) = G.degree v - 4 := by
    field_simp
  rw [hmul]

/-- With every edge of weight at least `n ≥ 7`, a vertex of degree three ends at zero. -/
theorem tfCharge_three {n : ℕ} (hn : 7 ≤ n)
    (hlight : ∀ u w, G.Adj u w → n ≤ G.degree u + G.degree w) {v : V} (hv : G.degree v = 3) :
    tfCharge G v = 0 := by
  rw [tfCharge_eq (by omega)]
  have h0 : ∑ x ∈ Finset.univ.filter (fun x : G.Dart => x.fst = v), takeThree G x.snd = 0 :=
    Finset.sum_eq_zero (fun x hx => by
      have hxv := (Finset.mem_filter.1 hx).2
      have := hlight _ _ x.adj
      rw [hxv, hv] at this
      unfold takeThree
      rw [ite_eq_right (by omega)])
  rw [h0, hv]
  unfold takeThree
  rw [ite_eq_left hv]
  norm_num

/-- A vertex of degree `k ≠ 3` ends with at least `k - 4 - k / 3`, and with `k - 4` if it has no
neighbour of degree three. -/
theorem tfCharge_ge {v : V} (hpos : 0 < G.degree v) (hv : G.degree v ≠ 3) :
    (G.degree v : ℚ) - 4 - G.degree v / 3 ≤ tfCharge G v ∧
      ((∀ w, G.Adj v w → G.degree w ≠ 3) → tfCharge G v = G.degree v - 4) := by
  rw [tfCharge_eq hpos]
  have ht : takeThree G v = 0 := by
    unfold takeThree
    rw [ite_eq_right hv]
  rw [ht, mul_zero, add_zero]
  constructor
  · have := Finset.sum_le_card_nsmul (Finset.univ.filter (fun x : G.Dart => x.fst = v))
      (fun x => takeThree G x.snd) (1 / 3) (fun x _ => by
        unfold takeThree
        split_ifs <;> norm_num)
    rw [G.dart_fst_fiber_card_eq_degree, nsmul_eq_mul] at this
    linarith
  · intro h
    rw [Finset.sum_eq_zero (fun x hx => by
      have hxv := (Finset.mem_filter.1 hx).2
      have := h x.snd (by rw [← hxv]; exact x.adj)
      unfold takeThree
      rw [ite_eq_right this]), sub_zero]

theorem sum_tfCharge (σ : Perm G.Dart) :
    ∑ x : G.Dart, ((1 - 4 / (G.degree x.fst : ℚ)) + (1 - 4 / (faceLen σ x : ℚ))) =
      ∑ v, tfCharge G v + ∑ x : G.Dart, (1 - 4 / (faceLen σ x : ℚ)) := by
  have hs : ∑ x : G.Dart, takeThree G x.snd = ∑ x : G.Dart, takeThree G x.fst :=
    Equiv.sum_comp (dartSymm G) (fun x : G.Dart => takeThree G x.fst)
  have hfib : ∑ v, tfCharge G v = ∑ x : G.Dart,
      ((1 - 4 / (G.degree x.fst : ℚ)) + takeThree G x.fst - takeThree G x.snd) :=
    Finset.sum_fiberwise Finset.univ (fun x : G.Dart => x.fst) _
  rw [hfib]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hs]
  ring

/-- **Ivančo's theorem for triangle-free graphs.** -/
theorem light_edge_triangleFree [Nonempty V] (g : ℕ) {σ : Perm G.Dart}
    (hσ : IsRotationSystem G σ) (hD : eulerDefect σ (dartSymm G) ≤ 2 * g)
    (hδ : ∀ v, 3 ≤ G.degree v) (hG : G.CliqueFree 3) :
    ∃ u v, G.Adj u v ∧ G.degree u + G.degree v ≤ triangleFreeBound g := by
  by_contra hcon
  push Not at hcon
  have hlight : ∀ u w, G.Adj u w → triangleFreeBound g + 1 ≤ G.degree u + G.degree w :=
    fun u w h => hcon u w h
  have hn9 : 9 ≤ triangleFreeBound g + 1 := by unfold triangleFreeBound; split_ifs <;> omega
  have hδ2 : ∀ v, 2 ≤ G.degree v := fun v => by have := hδ v; omega
  obtain ⟨v0⟩ := ‹Nonempty V›
  obtain ⟨u0, hu0⟩ : ∃ u, G.Adj v0 u := by
    have hpos : 0 < (G.neighborFinset v0).card := by
      rw [G.card_neighborFinset_eq_degree]
      have := hδ v0
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
    exact ⟨u, (G.mem_neighborFinset _ _).1 hu⟩
  have hK : (1 : ℚ) ≤ numComponents σ (dartSymm G) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2
      (Nat.card_ne_zero.2 ⟨⟨Quotient.mk (compSetoid σ (dartSymm G)) ⟨(v0, u0), hu0⟩⟩,
        inferInstance⟩)
  have hD' : (eulerDefect σ (dartSymm G) : ℚ) ≤ 2 * g := by exact_mod_cast hD
  have htot := sum_dart_charge hσ
  have hscale : ∑ x : G.Dart, ((1 - 4 / (G.degree x.fst : ℚ)) + (1 - 4 / (faceLen σ x : ℚ))) =
      2 / 3 * ∑ d : G.Dart, ((1 - 6 / (G.degree d.fst : ℚ)) + (2 - 6 / (faceLen σ d : ℚ))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  rw [htot, sum_tfCharge σ] at hscale
  have hface : 0 ≤ ∑ x : G.Dart, (1 - 4 / (faceLen σ x : ℚ)) := by
    refine Finset.sum_nonneg (fun x _ => ?_)
    have h4 : (4 : ℚ) ≤ faceLen σ x := by exact_mod_cast four_le_faceLen hσ hδ2 hG x
    rw [sub_nonneg, div_le_one (by linarith)]
    exact h4
  have hupper : ∑ v, tfCharge G v ≤ 8 * (g : ℚ) - 8 := by linarith
  -- every vertex ends nonnegative
  have hnonneg : ∀ v, 0 ≤ tfCharge G v := by
    intro v
    by_cases hv : G.degree v = 3
    · rw [tfCharge_three (by omega) hlight hv]
    · have hv4 : 4 ≤ G.degree v := by have := hδ v; omega
      by_cases hn3 : ∀ w, G.Adj v w → G.degree w ≠ 3
      · rw [(tfCharge_ge (by omega) hv).2 hn3]
        have : (4 : ℚ) ≤ G.degree v := by exact_mod_cast hv4
        linarith
      · push Not at hn3
        obtain ⟨w, hw, hw3⟩ := hn3
        have := hlight v w hw
        have hv6 : (6 : ℚ) ≤ G.degree v := by exact_mod_cast (by omega : 6 ≤ G.degree v)
        have := (tfCharge_ge (by omega) hv).1
        linarith
  have hsum0 := Finset.sum_nonneg (fun v (_ : v ∈ Finset.univ) => hnonneg v)
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · norm_num at hupper
    linarith
  have hb : triangleFreeBound g = 4 * g + 5 := by
    unfold triangleFreeBound
    rw [ite_eq_right (by omega)]
  rw [hb] at hlight
  have hg' : (1 : ℚ) ≤ g := by exact_mod_cast hg
  by_cases hex : ∃ u, G.degree u = 3
  · obtain ⟨u, hu3⟩ := hex
    have hsub : ∑ w ∈ G.neighborFinset u, tfCharge G w ≤ ∑ v, tfCharge G v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hnonneg v)
    have hlow : ∀ w ∈ G.neighborFinset u, (8 * (g : ℚ) - 6) / 3 ≤ tfCharge G w := by
      intro w hw
      have hadj := (G.mem_neighborFinset _ _).1 hw
      have := hlight u w hadj
      rw [hu3] at this
      have hw0 : 4 * g + 3 ≤ G.degree w := by omega
      have hw' : 4 * (g : ℚ) + 3 ≤ G.degree w := by exact_mod_cast hw0
      have := (tfCharge_ge (G := G) (v := w) (by omega) (by omega)).1
      linarith
    have h1 := Finset.card_nsmul_le_sum (G.neighborFinset u) (tfCharge G) _ hlow
    rw [nsmul_eq_mul, G.card_neighborFinset_eq_degree, hu3] at h1
    push_cast at h1
    linarith
  · push Not at hex
    have hno : ∀ v w, G.Adj v w → G.degree w ≠ 3 := fun v w _ => hex w
    obtain ⟨u, -, hu⟩ :=
      Finset.exists_min_image Finset.univ (fun v => G.degree v) Finset.univ_nonempty
    have hd4 : 4 ≤ G.degree u := by have := hδ u; have := hex u; omega
    have hsub : ∑ w ∈ G.neighborFinset u, tfCharge G w ≤ ∑ v, tfCharge G v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hnonneg v)
    have hlow : ∀ w ∈ G.neighborFinset u, 2 * (g : ℚ) - 1 ≤ tfCharge G w := by
      intro w hw
      have hadj := (G.mem_neighborFinset _ _).1 hw
      rw [(tfCharge_ge (by have := hδ w; omega) (hex w)).2 (hno w)]
      have h1 : ((4 * g + 5 + 1 : ℕ) : ℚ) ≤ G.degree u + G.degree w := by
        exact_mod_cast hlight u w hadj
      have h2 : (G.degree u : ℚ) ≤ G.degree w := by exact_mod_cast hu w (Finset.mem_univ _)
      push_cast at h1
      linarith
    have h1 := Finset.card_nsmul_le_sum (G.neighborFinset u) (tfCharge G) _ hlow
    rw [nsmul_eq_mul, G.card_neighborFinset_eq_degree] at h1
    have hd4' : (4 : ℚ) ≤ G.degree u := by exact_mod_cast hd4
    nlinarith

end Ivanco
