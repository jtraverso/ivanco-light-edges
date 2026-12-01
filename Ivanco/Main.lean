/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Ivanco.Discharging
public import Ivanco.Arith
public import Kotzig.Main

/-!
# Ivančo's theorem: light edges in graphs on orientable surfaces

`light_edge`: a finite simple graph of minimum degree at least three with a rotation system of
Euler defect at most `2 g` (an embedding in the orientable surface of genus `g`) has an edge of
weight at most `ivancoBound g = max (2 g + 13) (4 g + 7)`.

For `g = 0` the rotation system is a plane map and this is the Kotzig–Borodin theorem, imported
from the registered entry *Kotzig's theorem on light edges*. For `g ≥ 1` suppose that every
edge has weight at least `n = ivancoBound g + 1`. After the discharging of
`Ivanco/Discharging.lean` all faces and vertices are nonnegative and the total is at most
`12 g - 12` by Euler's formula. If some vertex has degree at most five, the `N ≥ 3` vertices
adjacent to such small vertices each end with at least `max (n - 8 - N) ((n - 15) / 2)`
(`hub_charge`), which is too much
(`hubs_beat_euler`). Otherwise all degrees are at least six, and the neighbours of a vertex of
minimum degree `d` already carry `d (max (n - d) d - 6) > 12 g - 12` (`nbrs_beat_euler`).
-/

@[expose] public section

namespace Ivanco

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability Kotzig

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem numComponents_pos {σ : Perm G.Dart} (d : G.Dart) :
    1 ≤ numComponents σ (dartSymm G) :=
  Nat.one_le_iff_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨Quotient.mk _ d⟩, inferInstance⟩)

variable {σ : Perm G.Dart} (hσ : IsRotationSystem G σ)
include hσ

/-- The final charge of a vertex adjacent to a small vertex. -/
theorem hub_charge (hδ : ∀ v, 3 ≤ G.degree v) (n : ℕ) (hn : 14 ≤ n)
    (hlight : ∀ u w, G.Adj u w → n ≤ G.degree u + G.degree w) {v : V} (hv : v ∈ hubs G) :
    (n : ℚ) - 8 - (hubs G).card ≤ vertexCharge σ v ∧
      ((n : ℚ) - 15) / 2 ≤ vertexCharge σ v := by
  have hsmall : ∀ u w, G.Adj u w → 11 ≤ G.degree u + G.degree w := fun u w h => by
    have := hlight u w h
    omega
  obtain ⟨u, hu, hu5⟩ := mem_hubs.1 hv
  have hk := hlight u v hu
  have hu3 := hδ u
  have hv5 : 5 < G.degree v := by omega
  have hm_le_u : max 3 (n - G.degree v) ≤ G.degree u := max_le hu3 (by omega)
  have hm5 : max 3 (n - G.degree v) ≤ 5 := hm_le_u.trans hu5
  have huN : G.degree u ≤ (hubs G).card := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (fun w hw =>
      mem_hubs.2 ⟨u, (G.mem_neighborFinset _ _).1 hw, hu5⟩)
  have hmN := hm_le_u.trans huN
  have hm3 : 3 ≤ max 3 (n - G.degree v) := le_max_left _ _
  have hmpos : (0 : ℚ) < (max 3 (n - G.degree v) : ℕ) := by exact_mod_cast (by omega)
  have hm5' : ((max 3 (n - G.degree v) : ℕ) : ℚ) ≤ 5 := by exact_mod_cast hm5
  have hτ0 : 0 ≤ (6 - ((max 3 (n - G.degree v) : ℕ) : ℚ)) / (max 3 (n - G.degree v) : ℕ) :=
    div_nonneg (by linarith) hmpos.le
  have hτ : ∀ w, G.Adj w v →
      take G w ≤ (6 - ((max 3 (n - G.degree v) : ℕ) : ℚ)) / (max 3 (n - G.degree v) : ℕ) := by
    intro w hw
    unfold take
    split_ifs with hw5
    · have hwm : max 3 (n - G.degree v) ≤ G.degree w :=
        max_le (hδ w) (by have := hlight w v hw; omega)
      have hwm' : ((max 3 (n - G.degree v) : ℕ) : ℚ) ≤ G.degree w := by exact_mod_cast hwm
      have hwpos : (0 : ℚ) < G.degree w := by linarith
      rw [div_le_div_iff₀ hwpos hmpos]
      nlinarith
    · exact hτ0
  have hS1 := sum_triPay_le_card hσ hδ hsmall _ hτ hτ0
  have hS2 := sum_triPay_le_hubs hσ hδ hsmall hv _ hτ hτ0
  rw [vertexCharge_eq hv5]
  exact hub_bound n (G.degree v) (hubs G).card _ hn hm5 hmN hS1 hS2

theorem vertexCharge_nonneg (hδ : ∀ v, 3 ≤ G.degree v) (n : ℕ) (hn : 15 ≤ n)
    (hlight : ∀ u w, G.Adj u w → n ≤ G.degree u + G.degree w) (v : V) :
    0 ≤ vertexCharge σ v := by
  have hsmall : ∀ u w, G.Adj u w → 11 ≤ G.degree u + G.degree w := fun u w h => by
    have := hlight u w h
    omega
  by_cases hv5 : G.degree v ≤ 5
  · exact vertexCharge_nonneg_of_small hσ hδ hsmall hv5
  · by_cases hv : v ∈ hubs G
    · have := (hub_charge hσ hδ n (by omega) hlight hv).2
      have hn' : (15 : ℚ) ≤ n := by exact_mod_cast hn
      linarith
    · rw [vertexCharge_of_not_hub hσ (by omega) hv]
      have : (6 : ℚ) ≤ G.degree v := by exact_mod_cast (by omega : 6 ≤ G.degree v)
      linarith

/-- **Ivančo's theorem** for `g ≥ 1`, by discharging. -/
theorem light_edge_of_one_le [Nonempty V] (g : ℕ) (hg : 1 ≤ g)
    (hD : eulerDefect σ (dartSymm G) ≤ 2 * g) (hδ : ∀ v, 3 ≤ G.degree v) :
    ∃ u v, G.Adj u v ∧ G.degree u + G.degree v ≤ ivancoBound g := by
  by_contra hcon
  push Not at hcon
  have hlight : ∀ u w, G.Adj u w → ivancoBound g + 1 ≤ G.degree u + G.degree w :=
    fun u w h => hcon u w h
  have hn : 16 ≤ ivancoBound g + 1 := by unfold ivancoBound; omega
  have hsmall : ∀ u w, G.Adj u w → 11 ≤ G.degree u + G.degree w := fun u w h => by
    have := hlight u w h
    omega
  obtain ⟨v0⟩ := ‹Nonempty V›
  obtain ⟨u0, hu0⟩ : ∃ u, G.Adj v0 u := by
    have hpos : 0 < (G.neighborFinset v0).card := by
      rw [G.card_neighborFinset_eq_degree]
      have := hδ v0
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
    exact ⟨u, (G.mem_neighborFinset _ _).1 hu⟩
  have hK : (1 : ℚ) ≤ numComponents σ (dartSymm G) := by
    exact_mod_cast numComponents_pos (σ := σ) ⟨(v0, u0), hu0⟩
  have hD' : (eulerDefect σ (dartSymm G) : ℚ) ≤ 2 * g := by exact_mod_cast hD
  have htot := sum_dart_charge hσ
  rw [dart_charge_split hσ] at htot
  have hface := sum_facePart_nonneg hσ (fun v => by have := hδ v; omega) hsmall
  have hfib : ∑ x : G.Dart, vertexPart σ x = ∑ v, vertexCharge σ v :=
    (Finset.sum_fiberwise Finset.univ (fun x : G.Dart => x.snd) (vertexPart σ)).symm
  have hupper : ∑ v, vertexCharge σ v ≤ 12 * (g : ℚ) - 12 := by linarith
  have hnonneg := vertexCharge_nonneg hσ hδ _ (by omega) hlight
  by_cases hex : ∃ u, G.degree u ≤ 5
  · obtain ⟨u, hu5⟩ := hex
    have huN : G.degree u ≤ (hubs G).card := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun w hw =>
        mem_hubs.2 ⟨u, (G.mem_neighborFinset _ _).1 hw, hu5⟩)
    have hN3 : 3 ≤ (hubs G).card := (hδ u).trans huN
    have hsub : ∑ v ∈ hubs G, vertexCharge σ v ≤ ∑ v, vertexCharge σ v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hnonneg v)
    have h1 := Finset.card_nsmul_le_sum (hubs G) (vertexCharge σ) _
      (fun v hv => (hub_charge hσ hδ _ (by omega) hlight hv).1)
    have h2 := Finset.card_nsmul_le_sum (hubs G) (vertexCharge σ) _
      (fun v hv => (hub_charge hσ hδ _ (by omega) hlight hv).2)
    rw [nsmul_eq_mul] at h1 h2
    rcases hubs_beat_euler g (hubs G).card hg hN3 with h | h <;> linarith
  · push Not at hex
    have hnohub : ∀ v, v ∉ hubs G := fun v hv => by
      obtain ⟨u, _, hu⟩ := mem_hubs.1 hv
      have := hex u
      omega
    obtain ⟨u, -, hu⟩ :=
      Finset.exists_min_image Finset.univ (fun v => G.degree v) Finset.univ_nonempty
    have hd6 : 6 ≤ G.degree u := hex u
    have hsub : ∑ w ∈ G.neighborFinset u, vertexCharge σ w ≤ ∑ v, vertexCharge σ v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hnonneg v)
    have hlow : ∀ w ∈ G.neighborFinset u,
        (((ivancoBound g + 1 : ℕ) : ℚ) - G.degree u - 6) ≤ vertexCharge σ w ∧
          ((G.degree u : ℚ) - 6) ≤ vertexCharge σ w := by
      intro w hw
      have hadj := (G.mem_neighborFinset _ _).1 hw
      rw [vertexCharge_of_not_hub hσ (hex w) (hnohub w)]
      have h1 : ((ivancoBound g + 1 : ℕ) : ℚ) ≤ G.degree u + G.degree w := by
        exact_mod_cast hlight u w hadj
      have h2 : (G.degree u : ℚ) ≤ G.degree w := by exact_mod_cast hu w (Finset.mem_univ _)
      constructor <;> linarith
    have h1 := Finset.card_nsmul_le_sum (G.neighborFinset u) (vertexCharge σ) _
      (fun w hw => (hlow w hw).1)
    have h2 := Finset.card_nsmul_le_sum (G.neighborFinset u) (vertexCharge σ) _
      (fun w hw => (hlow w hw).2)
    rw [nsmul_eq_mul, G.card_neighborFinset_eq_degree] at h1 h2
    rcases nbrs_beat_euler g (G.degree u) hg hd6 with h | h <;> linarith

omit hσ in
/-- **Ivančo's theorem.** A finite simple graph of minimum degree at least three with a rotation
system of Euler defect at most `2 g` has an edge of weight at most `max (2 g + 13) (4 g + 7)`. -/
theorem light_edge [Nonempty V] (g : ℕ) (hσ : IsRotationSystem G σ)
    (hD : eulerDefect σ (dartSymm G) ≤ 2 * g) (hδ : ∀ v, 3 ≤ G.degree v) :
    ∃ u v, G.Adj u v ∧ G.degree u + G.degree v ≤ ivancoBound g := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have h0 : eulerDefect σ (dartSymm G) = 0 :=
      le_antisymm (by simpa using hD) (eulerDefect_nonneg _ _)
    obtain ⟨u, v, h, hw⟩ := kotzig_borodin (G := G) ⟨⟨σ, hσ, h0⟩⟩ hδ
    exact ⟨u, v, h, by simpa [ivancoBound] using hw⟩
  · exact light_edge_of_one_le hσ g hg hD hδ

end Ivanco
