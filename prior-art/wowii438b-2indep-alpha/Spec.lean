import Mathlib

/-!
# Graffiti.pc (Written on the Wall II) Conjecture 438b

Let `G` be a connected graph on `n > 3` vertices. Then
`α₂(G) ≤ α(G) + α(G[V − H₂]) + |E(G[H₂])|`, where `H₂` is the set of vertices of degree at most 2.

We prove `α₂(G) ≤ α(G) + α(G[V − A]) + |E(G[A])|` for every finite simple graph and every vertex
set `A` (`bound_any`); 438b is the case `A = H₂` (and 438a the case `A` = minimum-degree vertices).
-/

open Finset

namespace WoWII438b

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `I` is 2-independent: every vertex of `I` has at most one neighbour in `I`. -/
def IsTwoIndependent (I : Finset V) : Prop :=
  ∀ v ∈ I, (G.neighborFinset v ∩ I).card ≤ 1

/-- `J` is independent. -/
def IsIndep (J : Finset V) : Prop := ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v

/-- The 2-independence number `α₂(G)`. -/
noncomputable def alpha2 : ℕ := sSup {k | ∃ I : Finset V, IsTwoIndependent G I ∧ I.card = k}

/-- The independence number of the induced subgraph `G[S]` (`S = univ` gives `α(G)`). -/
noncomputable def alphaOn (S : Finset V) : ℕ :=
  sSup {k | ∃ J : Finset V, J ⊆ S ∧ IsIndep G J ∧ J.card = k}

/-- `H₂`: the vertices of degree at most two. -/
def H2 : Finset V := univ.filter (fun v => G.degree v ≤ 2)

/-- The edges of `G` with both ends in `S` (the edges of `G[S]`), as a graph on `V`. -/
def inducedOn (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

instance (S : Finset V) : DecidableRel (inducedOn G S).Adj := fun a b => by
  unfold inducedOn; infer_instance

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII438b.wowii438b`. -/
def spec : Prop :=
  alpha2 G ≤ alphaOn G univ + alphaOn G (univ \ H2 G) + (inducedOn G (H2 G)).edgeFinset.card
end WoWII438b

