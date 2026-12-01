/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Arithmetic for Ivančo's bound

`ivancoBound g = max (2 g + 13) (4 g + 7)`, i.e. `2 g + 13` for `g ≤ 3` and `4 g + 7` for
`g ≥ 3`. Writing `n = ivancoBound g + 1` for the smallest forbidden weight:

* `hub_bound`: the final charge `k - 6 - S` of a vertex of degree `k` adjacent to a vertex of
  degree at most five is at least `n - 8 - N` and at least `(n - 15) / 2`, where `N` is the
  number of such vertices and `S` is bounded by the two estimates of the discharging;
* `hubs_beat_euler`: `N` such vertices carry more than `12 g - 12`;
* `nbrs_beat_euler`: so do the `d ≥ 6` neighbours of a vertex of minimum degree `d` when all
  degrees are at least six.
-/

@[expose] public section

namespace Ivanco

/-- Ivančo's bound on the weight of a light edge in genus `g`. -/
def ivancoBound (g : ℕ) : ℕ := max (2 * g + 13) (4 * g + 7)

theorem ivancoBound_of_le_three {g : ℕ} (hg : g ≤ 3) : ivancoBound g = 2 * g + 13 := by
  unfold ivancoBound; omega

theorem ivancoBound_of_three_le {g : ℕ} (hg : 3 ≤ g) : ivancoBound g = 4 * g + 7 := by
  unfold ivancoBound; omega

theorem hub_bound (n k N : ℕ) (S : ℚ) (hn : 14 ≤ n) (hm5 : max 3 (n - k) ≤ 5)
    (hmN : max 3 (n - k) ≤ N)
    (hS1 : S ≤ k * ((6 - (max 3 (n - k) : ℕ)) / (max 3 (n - k) : ℕ)) / 2)
    (hS2 : S ≤ ((6 - (max 3 (n - k) : ℕ)) / (max 3 (n - k) : ℕ)) / 2 * (2 * ((N : ℚ) - 1))) :
    (n : ℚ) - 8 - N ≤ k - 6 - S ∧ ((n : ℚ) - 15) / 2 ≤ k - 6 - S := by
  obtain ⟨m, hm⟩ : ∃ m, m = max 3 (n - k) := ⟨_, rfl⟩
  rw [← hm] at hm5 hmN hS1 hS2
  have hN : (3 : ℚ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have h3 : 3 ≤ m := hm ▸ le_max_left _ _
  rcases (by omega : m = 3 ∨ m = 4 ∨ m = 5) with rfl | rfl | rfl
  · have hk : (n : ℚ) ≤ k + 3 := by exact_mod_cast (by omega : n ≤ k + 3)
    norm_num at hS1 hS2
    constructor <;> linarith
  · have hk : (n : ℚ) = k + 4 := by exact_mod_cast (by omega : n = k + 4)
    have hn' : (14 : ℚ) ≤ n := by exact_mod_cast hn
    norm_num at hS1 hS2
    constructor <;> linarith
  · have hk : (n : ℚ) = k + 5 := by exact_mod_cast (by omega : n = k + 5)
    have hn' : (14 : ℚ) ≤ n := by exact_mod_cast hn
    have hN5 : (5 : ℚ) ≤ N := by exact_mod_cast hmN
    norm_num at hS1 hS2
    constructor <;> linarith

theorem hubs_beat_euler (g N : ℕ) (hg : 1 ≤ g) (hN : 3 ≤ N) :
    12 * (g : ℚ) - 12 < N * (((ivancoBound g + 1 : ℕ) : ℚ) - 8 - N) ∨
      12 * (g : ℚ) - 12 < N * ((((ivancoBound g + 1 : ℕ) : ℚ) - 15) / 2) := by
  have hN' : (3 : ℚ) ≤ N := by exact_mod_cast hN
  rcases (by omega : g = 1 ∨ g = 2 ∨ 3 ≤ g) with rfl | rfl | hg3
  · right
    rw [ivancoBound_of_le_three (by norm_num)]
    push_cast
    nlinarith
  · rw [ivancoBound_of_le_three (by norm_num)]
    push_cast
    by_cases h8 : N ≤ 8
    · left
      have h8' : (N : ℚ) ≤ 8 := by exact_mod_cast h8
      nlinarith
    · right
      have h9 : (9 : ℚ) ≤ N := by exact_mod_cast (by omega : 9 ≤ N)
      nlinarith
  · rw [ivancoBound_of_three_le hg3]
    have hg' : (3 : ℚ) ≤ g := by exact_mod_cast hg3
    push_cast
    by_cases hs : N + 3 ≤ 4 * g
    · left
      have hs' : (N : ℚ) + 3 ≤ 4 * g := by exact_mod_cast hs
      nlinarith [mul_nonneg (sub_nonneg.2 hN') (sub_nonneg.2 hs')]
    · right
      have hs' : 4 * (g : ℚ) - 2 ≤ N := by
        have : 4 * g ≤ N + 2 := by omega
        have : (4 * g : ℚ) ≤ N + 2 := by exact_mod_cast this
        linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hs') (by linarith : (0 : ℚ) ≤ 4 * g - 7),
        mul_nonneg (sub_nonneg.2 hg') (by linarith : (0 : ℚ) ≤ 8 * g - 6)]

theorem nbrs_beat_euler (g d : ℕ) (hg : 1 ≤ g) (hd : 6 ≤ d) :
    12 * (g : ℚ) - 12 < d * (((ivancoBound g + 1 : ℕ) : ℚ) - d - 6) ∨
      12 * (g : ℚ) - 12 < d * ((d : ℚ) - 6) := by
  have hd' : (6 : ℚ) ≤ d := by exact_mod_cast hd
  rcases (by omega : g = 1 ∨ g = 2 ∨ 3 ≤ g) with rfl | rfl | hg3
  · rw [ivancoBound_of_le_three (by norm_num)]
    push_cast
    by_cases h9 : d ≤ 9
    · left
      have h9' : (d : ℚ) ≤ 9 := by exact_mod_cast h9
      nlinarith
    · right
      have h10 : (10 : ℚ) ≤ d := by exact_mod_cast (by omega : 10 ≤ d)
      nlinarith
  · rw [ivancoBound_of_le_three (by norm_num)]
    push_cast
    by_cases h9 : d ≤ 9
    · left
      have h9' : (d : ℚ) ≤ 9 := by exact_mod_cast h9
      nlinarith
    · right
      have h10 : (10 : ℚ) ≤ d := by exact_mod_cast (by omega : 10 ≤ d)
      nlinarith
  · rw [ivancoBound_of_three_le hg3]
    have hg' : (3 : ℚ) ≤ g := by exact_mod_cast hg3
    push_cast
    by_cases hs : d + 4 ≤ 4 * g
    · left
      have hs' : (d : ℚ) + 4 ≤ 4 * g := by exact_mod_cast hs
      nlinarith [mul_nonneg (sub_nonneg.2 hd') (by linarith : (0 : ℚ) ≤ 4 * g - 4 - d)]
    · right
      have hs' : 4 * (g : ℚ) - 3 ≤ d := by
        have : 4 * g ≤ d + 3 := by omega
        have : (4 * g : ℚ) ≤ d + 3 := by exact_mod_cast this
        linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hs') (by linarith : (0 : ℚ) ≤ 4 * g - 9),
        mul_nonneg (sub_nonneg.2 hg') (by linarith : (0 : ℚ) ≤ 16 * g - 12)]

end Ivanco
