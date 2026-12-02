/-
  Graffiti.pc, Written on the Wall II, conjecture 381 (WoW II catalogue, uhd.edu):
    "If T is a tree on n > 2 vertices, then γT(T) ≥ number of isolates of <N(S(T))> / (Δ(S(T)) - 1),
     where S(T) is the set of support vertices."
  Δ(S(T)) = maximum degree (in T) of a support vertex.
-/
import Mathlib

open Finset

namespace WoWII381

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Support vertices: vertices adjacent to a leaf (degree-1 vertex). -/
def supports : Finset V := univ.filter (fun s => ∃ v, G.Adj s v ∧ G.degree v = 1)

/-- `N(S)`: the (open) neighbourhood of the support vertices. -/
def NS : Finset V := univ.filter (fun v => ∃ s ∈ supports G, G.Adj s v)

/-- Isolated vertices of the induced subgraph `<N(S)>`. -/
def isoNS : Finset V := (NS G).filter (fun v => ∀ u, G.Adj v u → u ∉ NS G)

/-- `Δ(S)`: maximum degree of a support vertex. -/
def DeltaS : ℕ := (supports G).sup (fun s => G.degree s)

/-- Total dominating set. -/
def IsTDS (D : Finset V) : Prop := ∀ v, ∃ u ∈ D, G.Adj v u

/-- Total domination number `γt` (minimum size of a total dominating set). -/
noncomputable def gammaT : ℕ := sInf {k | ∃ D : Finset V, IsTDS G D ∧ D.card = k}

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII381.wowii381`. -/
def spec : Prop :=
  ∀ (hT : G.IsTree) (hn : 3 ≤ Fintype.card V),
    (isoNS G).card ≤ (DeltaS G - 1) * gammaT G ∧
    ((supports G).Nonempty → ((isoNS G).card : ℚ) / ((DeltaS G : ℚ) - 1) ≤ gammaT G)

end WoWII381
