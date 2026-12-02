import Mathlib

/-!
# Graffiti.pc (Written on the Wall II) Conjecture 393b

If `G` is a connected graph on `n > 2` vertices, then
`γ₂(G) ≤ |V − N(N(P))| + |E(G[N(P)])| + |{v : |N(v) ∩ N(P)| = 1}|`, where `P` is the set of pendants.

We prove it for every finite simple graph and every vertex set `P`.
`E(G[S])` is formalised as the edge set of the spanning subgraph `inducedOn G S` whose edges are
exactly the edges of `G` with both ends in `S`.
-/

open Finset

namespace WoWII393b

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

/-- The edges of `G` with both ends in `S` (the edges of the induced subgraph `G[S]`),
as a graph on `V`. -/
def inducedOn (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

instance (S : Finset V) : DecidableRel (inducedOn G S).Adj := fun a b => by
  unfold inducedOn; infer_instance

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII393b.wowii393b`. -/
def spec : Prop :=
  gamma2 G ≤ (univ \ nbhd G (nbhd G (pendants G))).card +
      (inducedOn G (nbhd G (pendants G))).edgeFinset.card +
      (univ.filter (fun v => (G.neighborFinset v ∩ nbhd G (pendants G)).card = 1)).card :=
  bound_any G (pendants G)
set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII393b.wowii393b`. -/
def spec : Prop :=
  gamma2 G ≤ (univ \ nbhd G (nbhd G (pendants G))).card +
      (inducedOn G (nbhd G (pendants G))).edgeFinset.card +
      (univ.filter (fun v => (G.neighborFinset v ∩ nbhd G (pendants G)).card = 1)).card

end WoWII393b
