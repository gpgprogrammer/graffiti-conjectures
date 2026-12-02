import Mathlib

/-!
# Graffiti.pc (Written on the Wall II) Conjecture 449

Let `G` be a connected graph on `n > 3` vertices. Then
`α₂(G) ≤ |V ∖ H₃| + ⌈(|E(G[H₃])| − 1)/2⌉`, where `H₃` is the set of vertices of degree at least 3.

We prove it for every finite simple graph. `E(G[S])` is formalised as the edge set of the
spanning subgraph `inducedOn G S` whose edges are the edges of `G` with both ends in `S`.
-/

open Finset

namespace WoWII449

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `I` is 2-independent: every vertex of `I` has at most one neighbour in `I`. -/
def IsTwoIndependent (I : Finset V) : Prop :=
  ∀ v ∈ I, (G.neighborFinset v ∩ I).card ≤ 1

/-- The 2-independence number `α₂(G)`. -/
noncomputable def alpha2 : ℕ := sSup {k | ∃ I : Finset V, IsTwoIndependent G I ∧ I.card = k}

/-- `H₃`: the vertices of degree at least three. -/
def H3 : Finset V := univ.filter (fun v => 3 ≤ G.degree v)

/-- The edges of `G` with both ends in `S` (the edges of the induced subgraph `G[S]`),
as a graph on `V`. -/
def inducedOn (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

instance (S : Finset V) : DecidableRel (inducedOn G S).Adj := fun a b => by
  unfold inducedOn; infer_instance

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII449.wowii449`. -/
def spec : Prop :=
  (alpha2 G : ℤ) ≤ ((univ \ H3 G).card : ℤ) +
      ⌈(((inducedOn G (H3 G)).edgeFinset.card : ℚ) - 1) / 2⌉
set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII449.wowii449`. -/
def spec : Prop :=
  (alpha2 G : ℤ) ≤ ((univ \ H3 G).card : ℤ) +
      ⌈(((inducedOn G (H3 G)).edgeFinset.card : ℚ) - 1) / 2⌉

end WoWII449
