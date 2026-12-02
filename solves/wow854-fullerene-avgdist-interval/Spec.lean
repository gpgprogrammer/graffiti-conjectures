/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 854 (fullerene section):
    "The average distance of a fullerene is not more than the number of vertices in a mean interval.
     Intervals are defined in 772."
  WoW 772: the interval [u,v] is the set of all vertices x with d(u,x) + d(x,v) = d(u,v).

  We prove the statement for EVERY finite connected graph (fullerenes included), pairwise:
  d(u,v) + 1 ≤ |[u,v]|. Hence any average of distances is at most the same average of interval
  sizes (minus one), under every averaging convention.
  This is deliberately STRONGER than the published statement in three ways: all connected graphs
  (fullerenes are a special case), every nonempty set of pairs (any averaging convention), and an extra
  margin of 1. The fullerene statement is the special case P = all pairs, G a fullerene.
-/
import Mathlib

open Finset

namespace WoW854

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The interval `[u,v]` (WoW 772). -/
noncomputable def interval (u v : V) : Finset V :=
  (univ : Finset V).filter (fun x => G.dist u x + G.dist x v = G.dist u v)

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW854.wow854`. -/
def spec : Prop :=
  ∀ (hG : G.Connected) (P : Finset (V × V)) (hP : P.Nonempty),
    (∑ p ∈ P, (G.dist p.1 p.2 : ℚ)) / P.card ≤
      (∑ p ∈ P, ((interval G p.1 p.2).card : ℚ)) / P.card - 1

end WoW854
