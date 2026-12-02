/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 300 (p. 80, Aug 1988):
    "If G is a tree then the (mean distance)(mean gravity) <= n-1."
  Gravity(u,v) = deg(u) deg(v) / ((n - 1) dist(u,v))  (WoW p. 84, conj. 348), u ≠ v.
  Means over ordered pairs of distinct vertices; `wow300_any_normalisation` covers every
  denominator >= n(n-1) (e.g. the mean entry of the n×n gravity / distance matrices).
  The n(n-1) normalisation used in `spec` gives the largest left-hand side, i.e. the strongest reading.
  n >= 2: for the one-vertex tree both means are averages over an empty set (undefined in the source).
-/
import Mathlib

open Finset

namespace WoW300

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def gravity (u v : V) : ℚ :=
  ((G.degree u : ℚ) * (G.degree v : ℚ)) / (((Fintype.card V : ℚ) - 1) * (G.dist u v : ℚ))

noncomputable def meanGravity : ℚ :=
  (∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) /
    ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))

noncomputable def meanDistance : ℚ :=
  (∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ)) /
    ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW300.wow300`. -/
def spec : Prop :=
  ∀ (hT : G.IsTree) (hn : 2 ≤ Fintype.card V),
    meanDistance G * meanGravity G ≤ (Fintype.card V : ℚ) - 1

end WoW300
