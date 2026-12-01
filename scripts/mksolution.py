import sys
src = open(sys.argv[1], encoding='utf-8').read()
head, rest = src.split("/-! ### Light edges -/", 1)
head = head.replace("public import Mathlib\n", "public import Mathlib\npublic import Ivanco.Main\npublic import Ivanco.TriangleFree\n", 1)
start = head.index("/-!\n# Ivan")
end_ = head.index("-/\n", start) + 3
doc = '''/-!
# Proofs of the statements in `IvancoChallenge.lean`

The definitions below are verbatim copies of those in `IvancoChallenge.lean`. They coincide
with those of the `LeanPool.K5MinorFreeChoosability` library of the registered entry
*Kuratowski's theorem* (`eulerDefect_eq_lib`, `isRotationSystem_iff_lib`). The theorems are
those of `Ivanco/Main.lean` (discharging on the rotation system, and Kotzig's theorem from the
registered entry *Kotzig's theorem on light edges* for `g = 0`) and
`Ivanco/TriangleFree.lean`.
-/
'''
head = head[:start] + doc + head[end_:]
bridge = '''/-! ### Agreement with the library -/

theorem eulerDefect_eq_lib {α : Type*} (σ τ : Perm α) :
    eulerDefect σ τ = LeanPool.K5MinorFreeChoosability.eulerDefect σ τ := rfl

theorem dartSymm_eq_lib {V : Type*} (G : SimpleGraph V) :
    dartSymm G = LeanPool.K5MinorFreeChoosability.dartSymm G := rfl

theorem isRotationSystem_iff_lib {V : Type*} (G : SimpleGraph V) (σ : Perm G.Dart) :
    IsRotationSystem G σ ↔ LeanPool.K5MinorFreeChoosability.IsRotationSystem G σ :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem exists_lib {V : Type*} {G : SimpleGraph V} {g : ℕ}
    (hG : EmbedsInOrientableSurface G g) :
    ∃ σ : Perm G.Dart, LeanPool.K5MinorFreeChoosability.IsRotationSystem G σ ∧
      LeanPool.K5MinorFreeChoosability.eulerDefect σ
        (LeanPool.K5MinorFreeChoosability.dartSymm G) ≤ 2 * g := by
  obtain ⟨σ, hσ, hD⟩ := hG
  exact ⟨σ, (isRotationSystem_iff_lib G σ).1 hσ, hD⟩

'''
proofs = {
"ivanco [Nonempty V]": '''  classical
  obtain ⟨σ, hσ, hD⟩ := exists_lib hG
  exact Ivanco.light_edge g hσ hD hδ''',
"ivanco_of_le_three": '''  obtain ⟨u, v, h, hw⟩ := ivanco g hG hδ
  exact ⟨u, v, h, by omega⟩''',
"ivanco_of_three_le": '''  obtain ⟨u, v, h, hw⟩ := ivanco g hG hδ
  exact ⟨u, v, h, by omega⟩''',
"ivanco_triangleFree_planar": '''  classical
  obtain ⟨σ, hσ, hD⟩ := exists_lib hG
  simpa [Ivanco.triangleFreeBound] using Ivanco.light_edge_triangleFree 0 hσ hD hδ h3''',
"ivanco_triangleFree [Nonempty V]": '''  classical
  obtain ⟨σ, hσ, hD⟩ := exists_lib hG
  obtain ⟨u, v, h, hw⟩ := Ivanco.light_edge_triangleFree g hσ hD hδ h3
  refine ⟨u, v, h, ?_⟩
  unfold Ivanco.triangleFreeBound at hw
  rw [ite_eq_right (by omega)] at hw
  exact hw''',
}
parts = rest.split("  sorry\n")
out = []
for p in parts[:-1]:
    key = None
    for k in proofs:
        if ("theorem " + k) in p:
            key = k
    assert key is not None, p[-200:]
    out.append(p + proofs[key] + "\n")
    del proofs[key]
out.append(parts[-1])
body = "".join(out)
body = body.replace(":= by\n  classical", ":= by\n  classical").replace(":= by\n  obtain", ":= by\n  obtain").replace(":= by\n  simpa", ":= by\n  simpa")
res = head + bridge + "/-! ### Light edges -/" + body
assert not proofs, proofs
open(sys.argv[2], 'w', encoding='utf-8').write(res)
