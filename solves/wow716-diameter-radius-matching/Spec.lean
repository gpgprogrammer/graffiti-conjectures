/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 716 (p. 106):
    "For every connected graph G: diameter(G) - radius(G) ≤ matching number of G."

  Matching number: the largest number of pairwise vertex-disjoint edges of G.
-/
import Mathlib

open scoped Classical

namespace WoW716

variable {α : Type*} [Fintype α]

/-- A set of edges of `G` that are pairwise vertex-disjoint (a matching). -/
def IsEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ x, x ∈ e → x ∉ f

/-- The matching number: the maximum size of a matching. -/
noncomputable def matchingNumber (G : SimpleGraph α) : ℕ :=
  ((Finset.univ : Finset (Finset (Sym2 α))).filter (IsEdgeMatching G)).sup Finset.card

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW716.wow716`. -/
def spec : Prop :=
  ∀ (G : SimpleGraph α) (hG : G.Connected),
    G.diam - G.radius.toNat ≤ matchingNumber G

end WoW716
