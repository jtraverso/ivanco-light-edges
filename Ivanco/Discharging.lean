/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Ivanco.Map
public import Kotzig.Discharging

/-!
# Discharging on a rotation system of any genus

Let `σ` be a rotation system of a finite simple graph `G` of minimum degree at least three in
which every edge has weight at least `11`, so that two vertices of degree at most five
(*small* vertices) are never adjacent. Every dart `x` carries the charge
`(1 - 6 / deg (tail x)) + (2 - 6 / |face x|)`, of total `6 · eulerDefect - 12 K`
(`sum_dart_charge`). The *corner* of `x` is the corner at the head of `x` between `x` and
`faceMap σ x`. We move charge as follows (`dart_charge_split`):

* a face of length at least four gives `1` to each of its corners at a small vertex (`gift`);
* a small vertex `u` of degree `d` receives `take u = (6 - d) / d` at each corner lying on a
  triangle (`triRecv`), half of it from each of the two other corners of that triangle
  (`triPay`).

Faces end nonnegative (`sum_facePart_nonneg`): a face of length `ℓ ≥ 4` has at most `ℓ / 2`
small corners. A small vertex ends nonnegative (`vertexCharge_nonneg_of_small`). A vertex `v` of
degree `k ≥ 6` ends with `k - 6` minus what it pays (`vertexCharge_eq`); it pays nothing if it
has no small neighbour, and otherwise at most `τ / 2` per corner, where `τ = (6 - m) / m` and
`m = max 3 (n - k)` bounds the degree of its small neighbours from below when every edge has
weight at least `n` (`sum_triPay_le_card`), and only at corners next to a neighbour that is
itself adjacent to a small vertex (`sum_triPay_le_hubs`).
-/

@[expose] public section

namespace Ivanco

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- What a face of length at least four gives to the corner of `x` when its vertex is small. -/
noncomputable def gift (σ : Perm G.Dart) (x : G.Dart) : ℚ :=
  if G.degree x.snd ≤ 5 ∧ 4 ≤ faceLen σ x then 1 else 0

/-- What the head of `x` receives at its corner when this corner lies on a triangle. -/
noncomputable def triRecv (σ : Perm G.Dart) (x : G.Dart) : ℚ :=
  if faceLen σ x = 3 then take G x.snd else 0

/-- What the head of `x` pays at its corner when this corner lies on a triangle: half of what
each of the two other corners of the triangle receives. -/
noncomputable def triPay (σ : Perm G.Dart) (x : G.Dart) : ℚ :=
  if faceLen σ x = 3 then (take G x.fst + take G (faceMap σ x).snd) / 2 else 0

/-- The part of the charge of `x` that stays at the head of `x`. -/
noncomputable def vertexPart (σ : Perm G.Dart) (x : G.Dart) : ℚ :=
  (1 - 6 / (G.degree x.snd : ℚ)) + gift σ x + triRecv σ x - triPay σ x

/-- The part of the charge of `x` that stays with its face. -/
noncomputable def facePart (σ : Perm G.Dart) (x : G.Dart) : ℚ :=
  (2 - 6 / (faceLen σ x : ℚ)) - gift σ x

/-- The final charge of a vertex: the sum of the vertex parts of the darts entering it. -/
noncomputable def vertexCharge (σ : Perm G.Dart) (v : V) : ℚ :=
  ∑ x ∈ Finset.univ.filter (fun x : G.Dart => x.snd = v), vertexPart σ x

/-- The vertices adjacent to a vertex of degree at most five. -/
noncomputable def hubs (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun w => ∃ u, G.Adj u w ∧ G.degree u ≤ 5)

omit [DecidableEq V] in
theorem mem_hubs {w : V} : w ∈ hubs G ↔ ∃ u, G.Adj u w ∧ G.degree u ≤ 5 := by
  simp [hubs]

theorem card_snd_fiber (v : V) :
    (Finset.univ.filter (fun x : G.Dart => x.snd = v)).card = G.degree v := by
  classical
  rw [← G.dart_fst_fiber_card_eq_degree v]
  refine Finset.card_nbij' (fun x => x.symm) (fun x => x.symm) ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp_all

omit [DecidableEq V] in
theorem take_nonneg (v : V) : 0 ≤ take G v := by
  unfold take
  split_ifs with h
  · have h5 : (G.degree v : ℚ) ≤ 5 := by exact_mod_cast h
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · exact le_rfl

omit [DecidableEq V] in
theorem take_eq_zero {v : V} (h : 5 < G.degree v) : take G v = 0 := by
  unfold take
  rw [ite_eq_right (by omega)]

omit [DecidableEq V] in
theorem triPay_nonneg (σ : Perm G.Dart) (x : G.Dart) : 0 ≤ triPay σ x := by
  unfold triPay
  split_ifs
  · exact div_nonneg (add_nonneg (take_nonneg _) (take_nonneg _)) (by norm_num)
  · exact le_rfl

variable {σ : Perm G.Dart} (hσ : IsRotationSystem G σ)
include hσ

omit [DecidableEq V] in
/-- The charge of the darts splits into vertex parts and face parts. -/
theorem dart_charge_split :
    ∑ d : G.Dart, ((1 - 6 / (G.degree d.fst : ℚ)) + (2 - 6 / (faceLen σ d : ℚ))) =
      ∑ x : G.Dart, vertexPart σ x + ∑ x : G.Dart, facePart σ x := by
  have h1 : ∑ x : G.Dart, (1 - 6 / (G.degree x.fst : ℚ)) =
      ∑ x : G.Dart, (1 - 6 / (G.degree x.snd : ℚ)) :=
    Equiv.sum_comp (dartSymm G) (fun x : G.Dart => (1 - 6 / (G.degree x.snd : ℚ)))
  have hA : ∑ x : G.Dart, (if faceLen σ x = 3 then take G x.fst else 0) =
      ∑ x : G.Dart, triRecv σ x := by
    rw [← Equiv.sum_comp (faceMap σ)
      (fun x : G.Dart => if faceLen σ x = 3 then take G x.fst else 0)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [faceLen_faceMap, faceMap_fst hσ]
    rfl
  have hB : ∑ x : G.Dart, (if faceLen σ x = 3 then take G (faceMap σ x).snd else 0) =
      ∑ x : G.Dart, triRecv σ x := by
    rw [← Equiv.sum_comp (faceMap σ) (triRecv σ)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold triRecv
    rw [faceLen_faceMap]
  have hP : ∑ x : G.Dart, triPay σ x = ∑ x : G.Dart, triRecv σ x := by
    have : ∀ x : G.Dart, triPay σ x = (if faceLen σ x = 3 then take G x.fst else 0) / 2 +
        (if faceLen σ x = 3 then take G (faceMap σ x).snd else 0) / 2 := by
      intro x
      unfold triPay
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.sum_div, hA, hB]
    ring
  have e0 : ∑ d : G.Dart, ((1 - 6 / (G.degree d.fst : ℚ)) + (2 - 6 / (faceLen σ d : ℚ))) =
      ∑ d : G.Dart, (1 - 6 / (G.degree d.fst : ℚ)) + ∑ d : G.Dart, (2 - 6 / (faceLen σ d : ℚ)) :=
    Finset.sum_add_distrib
  have e1 : ∑ x : G.Dart, vertexPart σ x = ∑ x : G.Dart, (1 - 6 / (G.degree x.snd : ℚ)) +
      ∑ x : G.Dart, gift σ x + ∑ x : G.Dart, triRecv σ x - ∑ x : G.Dart, triPay σ x := by
    unfold vertexPart
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e2 : ∑ x : G.Dart, facePart σ x =
      ∑ x : G.Dart, (2 - 6 / (faceLen σ x : ℚ)) - ∑ x : G.Dart, gift σ x := by
    unfold facePart
    rw [Finset.sum_sub_distrib]
  rw [e0, e1, e2, h1, hP]
  ring

/-! ### Faces -/

theorem sum_facePart_nonneg (hδ : ∀ v, 2 ≤ G.degree v)
    (hsmall : ∀ u w, G.Adj u w → 11 ≤ G.degree u + G.degree w) :
    0 ≤ ∑ x : G.Dart, facePart σ x := by
  rw [← sum_avg_cls (SameCycle.setoid (faceMap σ))]
  refine Finset.sum_nonneg (fun x _ => div_nonneg ?_ (Nat.cast_nonneg _))
  set O := cls (SameCycle.setoid (faceMap σ)) x with hO
  have hlen : ∀ y ∈ O, faceLen σ y = O.card := fun y hy => faceLen_eq_of_mem hy
  have hℓ3 : 3 ≤ O.card := three_le_faceLen hσ hδ x
  have hpos : (0 : ℚ) < O.card := by exact_mod_cast (by omega : 0 < O.card)
  have hbase : ∑ y ∈ O, (2 - 6 / (faceLen σ y : ℚ)) = 2 * O.card - 6 := by
    rw [Finset.sum_congr rfl (fun y hy => show (2 - 6 / (faceLen σ y : ℚ)) =
      2 - 6 / (O.card : ℚ) by rw [hlen y hy]), Finset.sum_const, nsmul_eq_mul]
    field_simp
  unfold facePart
  rw [Finset.sum_sub_distrib, hbase]
  rcases Nat.lt_or_ge O.card 4 with h3 | h4
  · have h0 : ∑ y ∈ O, gift σ y = 0 :=
      Finset.sum_eq_zero (fun y hy => by
        unfold gift
        rw [ite_eq_right (by rw [hlen y hy]; omega)])
    have : O.card = 3 := by omega
    rw [h0, this]
    norm_num
  · have hle : ∑ y ∈ O, gift σ y ≤ ((O.filter (fun y => G.degree y.snd ≤ 5)).card : ℚ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_le_sum (fun y _ => ?_)
      unfold gift
      split_ifs <;> simp_all
    have h2t := card_add_card_le_of_not (faceMap σ) (O := O) (fun y => G.degree y.snd ≤ 5)
      (fun y hy => mem_cls.2 (sameCycle_apply_right.2 (mem_cls.1 hy)))
      (fun y _ hy hfy => by
        have hy' : G.degree y.snd ≤ 5 := hy
        have hfy' : G.degree (faceMap σ y).snd ≤ 5 := hfy
        have hadj := (faceMap σ y).adj
        rw [faceMap_fst hσ] at hadj
        have := hsmall _ _ hadj
        omega)
    have hcast : (((O.filter (fun y => G.degree y.snd ≤ 5)).card +
        (O.filter (fun y => G.degree y.snd ≤ 5)).card : ℕ) : ℚ) ≤ (O.card : ℚ) := by
      exact_mod_cast h2t
    have h4' : (4 : ℚ) ≤ O.card := by exact_mod_cast h4
    push_cast at hcast
    linarith

/-! ### Vertices -/

/-- A small vertex ends with a nonnegative charge. -/
theorem vertexCharge_nonneg_of_small (hδ : ∀ v, 3 ≤ G.degree v)
    (hsmall : ∀ u w, G.Adj u w → 11 ≤ G.degree u + G.degree w) {v : V}
    (hv : G.degree v ≤ 5) : 0 ≤ vertexCharge σ v := by
  refine Finset.sum_nonneg (fun x hx => ?_)
  have hxv : x.snd = v := (Finset.mem_filter.1 hx).2
  have hd3 := hδ v
  have hdpos : (0 : ℚ) < G.degree v := by exact_mod_cast (by omega : 0 < G.degree v)
  have hpay : triPay σ x = 0 := by
    unfold triPay
    split_ifs
    · have h1 : take G x.fst = 0 := take_eq_zero (by
        have := hsmall _ _ x.adj
        rw [hxv] at this
        omega)
      have h2 : take G (faceMap σ x).snd = 0 := take_eq_zero (by
        have := hsmall _ _ (faceMap σ x).adj
        rw [faceMap_fst hσ, hxv] at this
        omega)
      rw [h1, h2]
      norm_num
    · rfl
  have htake : take G v = (6 - (G.degree v : ℚ)) / G.degree v := by
    unfold take
    rw [ite_eq_left hv]
  have hrecv : take G v ≤ gift σ x + triRecv σ x := by
    have hℓ := three_le_faceLen hσ (fun w => by have := hδ w; omega) x
    unfold gift triRecv
    rw [hxv]
    rcases Nat.lt_or_ge (faceLen σ x) 4 with h | h
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp
    · rw [ite_eq_left ⟨hv, h⟩, ite_eq_right (by omega), htake]
      rw [div_le_iff₀ hdpos]
      have : (3 : ℚ) ≤ G.degree v := by exact_mod_cast hd3
      linarith
  unfold vertexPart
  rw [hpay, hxv]
  have hz : (1 - 6 / (G.degree v : ℚ)) + take G v = 0 := by
    rw [htake, sub_div, div_self hdpos.ne']
    ring
  linarith

omit hσ in
/-- A vertex of degree at least six ends with `deg v - 6` minus what it pays. -/
theorem vertexCharge_eq {v : V} (hv : 5 < G.degree v) :
    vertexCharge σ v = (G.degree v - 6) -
      ∑ x ∈ Finset.univ.filter (fun x : G.Dart => x.snd = v), triPay σ x := by
  unfold vertexCharge vertexPart
  have hkpos : (0 : ℚ) < G.degree v := by exact_mod_cast (by omega : 0 < G.degree v)
  have h : ∀ x ∈ Finset.univ.filter (fun x : G.Dart => x.snd = v),
      (1 - 6 / (G.degree x.snd : ℚ)) + gift σ x + triRecv σ x - triPay σ x =
        (1 - 6 / (G.degree v : ℚ)) - triPay σ x := by
    intro x hx
    have hxv : x.snd = v := (Finset.mem_filter.1 hx).2
    have hg : gift σ x = 0 := by
      unfold gift
      rw [ite_eq_right (by rw [hxv]; omega)]
    have hr : triRecv σ x = 0 := by
      unfold triRecv
      rw [hxv, take_eq_zero hv]
      simp
    rw [hg, hr, hxv]
    ring
  have hmul : (G.degree v : ℚ) * (1 - 6 / (G.degree v : ℚ)) = G.degree v - 6 := by
    field_simp
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, card_snd_fiber,
    nsmul_eq_mul, hmul]

/-- At a corner on a triangle, at most one of the two other vertices is small, and a small one
has all its neighbours among the hubs. -/
theorem triPay_le (hδ : ∀ v, 3 ≤ G.degree v)
    (hsmall : ∀ u w, G.Adj u w → 11 ≤ G.degree u + G.degree w) {v : V} (τ : ℚ)
    (hτ : ∀ w, G.Adj w v → take G w ≤ τ) (hτ0 : 0 ≤ τ) {x : G.Dart} (hxv : x.snd = v) :
    triPay σ x ≤ τ / 2 ∧
      triPay σ x ≤ τ / 2 * ((if x.fst ∈ hubs G then 1 else 0) +
        (if (faceMap σ x).snd ∈ hubs G then 1 else 0)) := by
  have hif : ∀ (p : Prop) [Decidable p], (0 : ℚ) ≤ if p then 1 else 0 := fun p _ => by
    split_ifs <;> norm_num
  have h1 := mul_nonneg hτ0 (hif (x.fst ∈ hubs G))
  have h2 := mul_nonneg hτ0 (hif ((faceMap σ x).snd ∈ hubs G))
  unfold triPay
  by_cases h3 : faceLen σ x = 3
  · rw [ite_eq_left h3]
    have hca : G.Adj (faceMap σ x).snd x.fst :=
      adj_of_faceLen_three hσ (fun w => by have := hδ w; omega) h3
    have hav : G.Adj x.fst v := by
      rw [← hxv]
      exact x.adj
    have hcv : G.Adj (faceMap σ x).snd v := by
      have := (faceMap σ x).adj
      rw [faceMap_fst hσ, hxv] at this
      exact this.symm
    by_cases ha : G.degree x.fst ≤ 5
    · have hc : take G (faceMap σ x).snd = 0 :=
        take_eq_zero (by have := hsmall _ _ hca; omega)
      have hhub : (faceMap σ x).snd ∈ hubs G := mem_hubs.2 ⟨x.fst, hca.symm, ha⟩
      rw [hc, ite_eq_left hhub]
      have := hτ _ hav
      constructor <;> nlinarith
    · rw [take_eq_zero (by omega : 5 < G.degree x.fst)]
      by_cases hc : G.degree (faceMap σ x).snd ≤ 5
      · have hhub : x.fst ∈ hubs G := mem_hubs.2 ⟨_, hca, hc⟩
        rw [ite_eq_left hhub]
        have := hτ _ hcv
        constructor <;> nlinarith
      · rw [take_eq_zero (by omega : 5 < G.degree (faceMap σ x).snd)]
        constructor <;> nlinarith
  · rw [ite_eq_right h3]
    constructor <;> nlinarith

theorem sum_triPay_le_card (hδ : ∀ v, 3 ≤ G.degree v)
    (hsmall : ∀ u w, G.Adj u w → 11 ≤ G.degree u + G.degree w) {v : V} (τ : ℚ)
    (hτ : ∀ w, G.Adj w v → take G w ≤ τ) (hτ0 : 0 ≤ τ) :
    ∑ x ∈ Finset.univ.filter (fun x : G.Dart => x.snd = v), triPay σ x ≤
      G.degree v * τ / 2 := by
  have := Finset.sum_le_card_nsmul (Finset.univ.filter (fun x : G.Dart => x.snd = v))
    (triPay σ) (τ / 2) (fun x hx =>
      (triPay_le hσ hδ hsmall τ hτ hτ0 (Finset.mem_filter.1 hx).2).1)
  rw [card_snd_fiber, nsmul_eq_mul] at this
  linarith

theorem sum_triPay_le_hubs (hδ : ∀ v, 3 ≤ G.degree v)
    (hsmall : ∀ u w, G.Adj u w → 11 ≤ G.degree u + G.degree w) {v : V} (hv : v ∈ hubs G)
    (τ : ℚ) (hτ : ∀ w, G.Adj w v → take G w ≤ τ) (hτ0 : 0 ≤ τ) :
    ∑ x ∈ Finset.univ.filter (fun x : G.Dart => x.snd = v), triPay σ x ≤
      τ / 2 * (2 * (((hubs G).card : ℚ) - 1)) := by
  set F := Finset.univ.filter (fun x : G.Dart => x.snd = v) with hF
  have hmemF : ∀ x ∈ F, x.snd = v := fun x hx => (Finset.mem_filter.1 hx).2
  have hle := Finset.sum_le_sum (s := F)
    (fun x hx => (triPay_le hσ hδ hsmall τ hτ hτ0 (hmemF x hx)).2)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole] at hle
  have hN : ((hubs G).erase v).card = (hubs G).card - 1 := Finset.card_erase_of_mem hv
  have hN1 : 1 ≤ (hubs G).card := Finset.card_pos.2 ⟨v, hv⟩
  have c1 : (F.filter (fun x => x.fst ∈ hubs G)).card ≤ ((hubs G).erase v).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.fst) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase] at hx ⊢
      exact ⟨fun h => x.adj.ne (h.trans (hmemF x hx.1).symm), hx.2⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hxy' : x.fst = y.fst := hxy
      exact (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext hxy' ((hmemF x hx.1).trans
        (hmemF y hy.1).symm))
  have c2 : (F.filter (fun x => (faceMap σ x).snd ∈ hubs G)).card ≤
      ((hubs G).erase v).card := by
    refine Finset.card_le_card_of_injOn (fun x => (faceMap σ x).snd) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase] at hx ⊢
      have hne := (faceMap σ x).adj.ne
      rw [faceMap_fst hσ, hmemF x hx.1] at hne
      exact ⟨fun h => hne h.symm, hx.2⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      have hxy' : (faceMap σ x).snd = (faceMap σ y).snd := hxy
      apply (faceMap σ).injective
      refine (SimpleGraph.Dart.ext_iff _ _).2 (Prod.ext ?_ hxy')
      change (faceMap σ x).fst = (faceMap σ y).fst
      rw [faceMap_fst hσ, faceMap_fst hσ, hmemF x hx.1, hmemF y hy.1]
  have c1' : ((F.filter (fun x => x.fst ∈ hubs G)).card : ℚ) ≤ ((hubs G).card : ℚ) - 1 := by
    have : (F.filter (fun x => x.fst ∈ hubs G)).card + 1 ≤ (hubs G).card := by omega
    have : (((F.filter (fun x => x.fst ∈ hubs G)).card + 1 : ℕ) : ℚ) ≤ (hubs G).card := by
      exact_mod_cast this
    push_cast at this
    linarith
  have c2' : ((F.filter (fun x => (faceMap σ x).snd ∈ hubs G)).card : ℚ) ≤
      ((hubs G).card : ℚ) - 1 := by
    have : (F.filter (fun x => (faceMap σ x).snd ∈ hubs G)).card + 1 ≤ (hubs G).card := by
      omega
    have : (((F.filter (fun x => (faceMap σ x).snd ∈ hubs G)).card + 1 : ℕ) : ℚ) ≤
        (hubs G).card := by
      exact_mod_cast this
    push_cast at this
    linarith
  have hτ2 : 0 ≤ τ / 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add c1' c2') hτ2]

/-- A vertex with no small neighbour (and degree at least six) keeps `deg v - 6`. -/
theorem vertexCharge_of_not_hub {v : V} (hv5 : 5 < G.degree v) (hv : v ∉ hubs G) :
    vertexCharge σ v = G.degree v - 6 := by
  rw [vertexCharge_eq hv5]
  have : ∀ x ∈ Finset.univ.filter (fun x : G.Dart => x.snd = v), triPay σ x = 0 := by
    intro x hx
    have hxv : x.snd = v := (Finset.mem_filter.1 hx).2
    unfold triPay
    split_ifs
    · have h1 : take G x.fst = 0 := take_eq_zero (by
        by_contra h
        exact hv (mem_hubs.2 ⟨x.fst, by rw [← hxv]; exact x.adj, by omega⟩))
      have h2 : take G (faceMap σ x).snd = 0 := take_eq_zero (by
        by_contra h
        have hadj := (faceMap σ x).adj
        rw [faceMap_fst hσ, hxv] at hadj
        exact hv (mem_hubs.2 ⟨_, hadj.symm, by omega⟩))
      rw [h1, h2]
      norm_num
    · rfl
  rw [Finset.sum_eq_zero this, sub_zero]

end Ivanco
