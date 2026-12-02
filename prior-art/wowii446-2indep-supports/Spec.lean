import Mathlib

/-!
# Graffiti.pc (Written on the Wall II) Conjecture 446

Let `G` be a connected graph on `n > 3` vertices. Then `α₂(G) ≤ pN(A) + |V ∖ S|`, where `A` is the
set of minimum degree vertices and `S` is the set of support vertices.

`α₂` is the 2-independence number (largest `I` with `G[I]` of maximum degree at most one) and
`pN(X)` is the number of vertices having exactly one neighbour in `X`.
-/

open Finset

namespace WoWII446

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `I` is 2-independent: every vertex of `I` has at most one neighbour in `I`. -/
def IsTwoIndependent (I : Finset V) : Prop :=
  ∀ v ∈ I, (G.neighborFinset v ∩ I).card ≤ 1

/-- The 2-independence number `α₂(G)`. -/
noncomputable def alpha2 : ℕ := sSup {k | ∃ I : Finset V, IsTwoIndependent G I ∧ I.card = k}

/-- `pN(X)`: the number of vertices with exactly one neighbour in `X`. -/
def pN (X : Finset V) : ℕ := (univ.filter (fun v => (G.neighborFinset v ∩ X).card = 1)).card

/-- Pendants (degree-one vertices). -/
def pendants : Finset V := univ.filter (fun v => G.degree v = 1)

/-- Support vertices: vertices adjacent to a pendant. -/
def supports : Finset V := univ.filter (fun v => ∃ p ∈ pendants G, G.Adj v p)

/-- Vertices of minimum degree. -/
def minDegVerts : Finset V := univ.filter (fun v => G.degree v = G.minDegree)

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII446.wowii446`. -/
def spec : Prop :=
  ∀ (hG : G.Connected) (h4 : 3 < Fintype.card V),
    alpha2 G ≤ pN G (minDegVerts G) + (univ \ supports G).card
set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII446.wowii446`. -/
def spec : Prop :=
  ∀ (hG : G.Connected) (h4 : 3 < Fintype.card V),
    alpha2 G ≤ pN G (minDegVerts G) + (univ \ supports G).card

end WoWII446
