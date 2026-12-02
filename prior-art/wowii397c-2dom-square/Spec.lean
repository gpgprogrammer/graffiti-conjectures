import Mathlib

/-!
# Graffiti.pc (Written on the Wall II) Conjecture 397c

If `G` is a connected graph on `n > 2` vertices, then `γ₂(G) ≤ |V − N(P)| + γ(G²)`,
where `P` is the set of pendants and `G²` is the square of `G`.
-/

open Finset

namespace WoWII397c

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `D` is 2-dominating: every vertex outside `D` has at least two neighbours in `D`. -/
def IsTwoDominating (D : Finset V) : Prop :=
  ∀ v, v ∉ D → 2 ≤ (G.neighborFinset v ∩ D).card

/-- The 2-domination number `γ₂(G)`. -/
noncomputable def gamma2 : ℕ := sInf {k | ∃ D : Finset V, IsTwoDominating G D ∧ D.card = k}

/-- `F` dominates the square `G²`: every vertex is within distance two of `F`. -/
def IsSqDominating (F : Finset V) : Prop :=
  ∀ v, ∃ x ∈ F, v = x ∨ G.Adj v x ∨ ∃ w, G.Adj v w ∧ G.Adj w x

/-- The domination number `γ(G²)` of the square of `G`. -/
noncomputable def gammaSq : ℕ := sInf {k | ∃ F : Finset V, IsSqDominating G F ∧ F.card = k}

/-- Open neighbourhood `N(X)` of a vertex set. -/
def nbhd (X : Finset V) : Finset V := univ.filter (fun v => ∃ u ∈ X, G.Adj v u)

/-- The set of pendants (degree-one vertices). -/
def pendants : Finset V := univ.filter (fun v => G.degree v = 1)

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII397c.wowii397c`. -/
def spec : Prop :=
  ∀ (hG : G.Connected) (h3 : 3 ≤ Fintype.card V),
    gamma2 G ≤ (univ \ nbhd G (pendants G)).card + gammaSq G
set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII397c.wowii397c`. -/
def spec : Prop :=
  ∀ (hG : G.Connected) (h3 : 3 ≤ Fintype.card V),
    gamma2 G ≤ (univ \ nbhd G (pendants G)).card + gammaSq G

end WoWII397c
