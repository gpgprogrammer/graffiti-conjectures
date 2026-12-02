/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 271 (p. 78,
  "Conjectures for arbitrary graphs (246:274)"):
    "(mean Gravity)(mean distance) <= sum of degrees."
  Gravity(u,v) = deg(u) deg(v) / ((n - 1) dist(u,v))   (WoW p. 84), for distinct u, v.
  WoW p. 84 (#348): the gravity matrix has entry 0 on the diagonal (and between components),
  and deg(u) deg(v) / ((n-1) d(u,v)) otherwise.
  G connected. "Mean" is ambiguous: over the n(n-1) ordered pairs of distinct vertices, or over
  all n^2 matrix entries. `wow271` uses the first; `wow271_any_normalisation` covers every
  denominator >= n(n-1), so both readings (and mixed ones) are included. The n(n-1) reading in `spec`
  gives the largest left-hand side, i.e. the strongest statement.
  n >= 2: for one vertex the means are averages over an empty set (undefined in the source).
-/
import Mathlib

open Finset

namespace WoW271

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Gravity of a pair of vertices (WoW p. 84). -/
noncomputable def gravity (u v : V) : ℚ :=
  ((G.degree u : ℚ) * (G.degree v : ℚ)) / (((Fintype.card V : ℚ) - 1) * (G.dist u v : ℚ))

/-- Mean gravity over ordered pairs of distinct vertices. -/
noncomputable def meanGravity : ℚ :=
  (∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) /
    ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))

/-- Mean distance over ordered pairs of distinct vertices. -/
noncomputable def meanDistance : ℚ :=
  (∑ p ∈ (univ : Finset V).offDiag, (G.dist p.1 p.2 : ℚ)) /
    ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW271.wow271`. -/
def spec : Prop :=
  ∀ (hG : G.Connected) (hn : 2 ≤ Fintype.card V),
    meanGravity G * meanDistance G ≤ ∑ v, (G.degree v : ℚ)

end WoW271
