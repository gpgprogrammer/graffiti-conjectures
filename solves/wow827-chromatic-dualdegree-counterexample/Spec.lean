/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 827 (p. 159, Feb 1996), connected graphs:
    "Chromatic number of G is not more than its average dual degree plus the number of positive eigenvalues."
  Dual degree of v = mean degree of the neighbours of v (defined for vertices of nonzero degree; every vertex
  of a connected graph with n >= 2 has one); eigenvalues are those of the adjacency matrix, and `nPos` counts
  positive eigenvalues WITH multiplicity (counting distinct values instead could only lower the right side).
  COUNTEREXAMPLE: K₈ and K₃ joined by one edge (11 vertices): χ = 8 > 131/22 + 2.
-/
import Mathlib

open Matrix Finset

namespace WoW827

section general
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Dual degree: mean degree of the neighbours of `v`. -/
noncomputable def dualDegree (v : V) : ℝ :=
  (∑ u ∈ H.neighborFinset v, (H.degree u : ℝ)) / (H.degree v : ℝ)

/-- Average dual degree. -/
noncomputable def avgDualDegree : ℝ := (∑ v, dualDegree H v) / (Fintype.card V : ℝ)

omit [Fintype V] [DecidableEq V] in
lemma adj_isHermitian : (H.adjMatrix ℝ).IsHermitian :=
  isHermitian_iff_isSymm.mpr (H.isSymm_adjMatrix)

/-- Number of positive adjacency eigenvalues (with multiplicity). -/
noncomputable def nPos : ℕ := (univ.filter (fun i => 0 < (adj_isHermitian H).eigenvalues i)).card

end general

/-- K₈ on `{0,…,7}`, a triangle on `{8,9,10}`, and the bridge `0 — 8`. -/
def G : SimpleGraph (Fin 11) where
  Adj i j := i ≠ j ∧ ((i.val < 8 ∧ j.val < 8) ∨ (8 ≤ i.val ∧ 8 ≤ j.val) ∨
    (i.val = 0 ∧ j.val = 8) ∨ (i.val = 8 ∧ j.val = 0))
  symm := ⟨fun i j ⟨h, h'⟩ => ⟨Ne.symm h, by omega⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance : DecidableRel G.Adj := fun i j => by
  unfold G; exact inferInstanceAs (Decidable (_ ∧ _))

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW827.wow827_witness`. -/
def spec : Prop :=
  (¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      2 ≤ Fintype.card V → H.Connected →
        (H.chromaticNumber.toNat : ℝ) ≤ avgDualDegree H + nPos H) ∧
    (G.Connected ∧ 2 ≤ Fintype.card (Fin 11) ∧
      (avgDualDegree G + nPos G : ℝ) < (G.chromaticNumber.toNat : ℝ))

end WoW827
