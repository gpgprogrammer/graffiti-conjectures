/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 718 (p. 107, Aug 1990):
    "mean of dual degree - mean degree <= scope of degree."
  Definitions (Brewster–Dinneen–Faber, Discrete Math. 147 (1995), glossary of Graffiti invariants):
    dual degree of v = mean of the degrees of the neighbours of v;
    scope of a vector = largest component - smallest component.
-/
import Mathlib

open Finset

namespace WoW718

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Dual degree: mean of the degrees of the neighbours of `v` (0 for an isolated vertex). -/
noncomputable def dualDegree (v : V) : ℚ :=
  (∑ u ∈ G.neighborFinset v, (G.degree u : ℚ)) / (G.degree v : ℚ)

/-- Mean of the dual-degree sequence. -/
noncomputable def meanDualDegree : ℚ := (∑ v, dualDegree G v) / (Fintype.card V : ℚ)

/-- Mean of the degree sequence. -/
noncomputable def meanDegree : ℚ := (∑ v, (G.degree v : ℚ)) / (Fintype.card V : ℚ)

/-- Scope of the degree sequence: max degree - min degree. -/
noncomputable def scopeDegree : ℚ := (G.maxDegree : ℚ) - (G.minDegree : ℚ)

lemma dualDegree_le_maxDegree (v : V) : dualDegree G v ≤ G.maxDegree := by
  unfold dualDegree
  rcases Nat.eq_zero_or_pos (G.degree v) with h | h
  · simp [h]
  · have hd : (0 : ℚ) < G.degree v := by exact_mod_cast h
    rw [div_le_iff₀ hd]
    calc (∑ u ∈ G.neighborFinset v, (G.degree u : ℚ))
        ≤ ∑ _u ∈ G.neighborFinset v, (G.maxDegree : ℚ) := by
          apply sum_le_sum; intro u _; exact_mod_cast G.degree_le_maxDegree u
      _ = (G.maxDegree : ℚ) * G.degree v := by
          rw [sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]; ring

/-- **WoW 718.** Holds for every finite graph with at least one vertex (no connectivity needed). -/
theorem wow718 [Nonempty V] : meanDualDegree G - meanDegree G ≤ scopeDegree G := by
  have hn : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold meanDualDegree meanDegree scopeDegree
  rw [← sub_div, div_le_iff₀ hn]
  have h1 : (∑ v, dualDegree G v) ≤ ∑ _v : V, (G.maxDegree : ℚ) :=
    sum_le_sum fun v _ => dualDegree_le_maxDegree G v
  have h2 : ∑ _v : V, (G.minDegree : ℚ) ≤ ∑ v, (G.degree v : ℚ) :=
    sum_le_sum fun v _ => by exact_mod_cast G.minDegree_le_degree v
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1 h2
  nlinarith

end WoW718

#print axioms WoW718.wow718
