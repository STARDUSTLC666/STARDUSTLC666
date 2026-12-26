import ModularCubeCover
open Finset ModularCubeCover

/-- Four moduli in dimension 13. The sharper bound costs 12 layers.
    The basic averaging bound alone would cost 16. -/
example (w : Fin 13 → ℕ) :
    ∃ S : Finset (Fin 13), S.Nonempty ∧
      ∀ p ∈ ({43,47,53,59} : Finset ℕ), ¬ p ∣ 1 + ∑ i ∈ S, w i := by
  apply exists_avoiding_subset (d:=12) w
  · simp only [mem_insert,mem_singleton]
    intro p h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  · decide +kernel

/-- A composite modulus with a repeated prime. -/
example (w : Fin 6 → ℕ) :
    ∃ S : Finset (Fin 6), S.Nonempty ∧ Nat.Coprime 175 (1 + ∑ i ∈ S, w i) := by
  exact exists_coprime_subset (N:=175) (d:=5) w (by decide)
    (by decide +kernel) (by decide +kernel)

#print axioms ModularCubeCover.affine_cover
#print axioms ModularCubeCover.layers_of_scaled_weights
#print axioms ModularCubeCover.layer_count
#print axioms ModularCubeCover.thirteen_scale
#print axioms ModularCubeCover.three_layers
#print axioms ModularCubeCover.exists_avoiding_subset
#print axioms ModularCubeCover.exists_coprime_subset
