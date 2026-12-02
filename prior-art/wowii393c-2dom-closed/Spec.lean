import Mathlib

/-!
# Graffiti.pc (Written on the Wall II) Conjecture 393c

If `G` is a connected graph on `n > 2` vertices, then
`γ₂(G) ≤ |V − N(N(P))| + |N(P)| + |{v : |N(v) ∩ N[P]| = 1}|`, where `P` is the set of pendants.

We prove it for every finite simple graph and every vertex set `P`; the statement for
`P` = pendants is `wowii393c`.
-/

open Finset

namespace WoWII393c

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `D` is 2-dominating: every vertex outside `D` has at least two neighbours in `D`. -/
def IsTwoDominating (D : Finset V) : Prop :=
  ∀ v, v ∉ D → 2 ≤ (G.neighborFinset v ∩ D).card

/-- The 2-domination number `γ₂(G)`. -/
noncomputable def gamma2 : ℕ := sInf {k | ∃ D : Finset V, IsTwoDominating G D ∧ D.card = k}

/-- Open neighbourhood `N(X)` of a vertex set. -/
def nbhd (X : Finset V) : Finset V := univ.filter (fun v => ∃ u ∈ X, G.Adj v u)

/-- The set of pendants (degree-one vertices). -/
def pendants : Finset V := univ.filter (fun v => G.degree v = 1)

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII393c.wowii393c`. -/
def spec : Prop :=
  gamma2 G ≤ (univ \ nbhd G (nbhd G (pendants G))).card + (nbhd G (pendants G)).card +
      (univ.filter (fun v =>
        (G.neighborFinset v ∩ (pendants G ∪ nbhd G (pendants G))).card = 1)).card :=
  bound_any G (pendants G)
set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII393c.wowii393c`. -/
def spec : Prop :=
  gamma2 G ≤ (univ \ nbhd G (nbhd G (pendants G))).card + (nbhd G (pendants G)).card +
      (univ.filter (fun v =>
        (G.neighborFinset v ∩ (pendants G ∪ nbhd G (pendants G))).card = 1)).card

end WoWII393c
