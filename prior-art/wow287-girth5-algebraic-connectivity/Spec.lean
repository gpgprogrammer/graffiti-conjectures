/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 287 (p. 79, girth >= 5 section):
    "If girth is >= 5 then the second smallest eigenvalue of Laplacian <= the sum of inverses of dual degrees."
  Dual degree of v = mean of the degrees of the neighbours of v. Graphs connected (global convention).
  Girth >= 5 for a simple graph = no 3-cycles and no 4-cycles (stated below in adjacency form).
-/
import Mathlib

open Matrix Finset

namespace WoW287

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma lapH : (G.lapMatrix ℝ).IsHermitian := G.isHermitian_lapMatrix ℝ

/-- Second smallest Laplacian eigenvalue (eigenvalues₀ lists the eigenvalues, with multiplicity, in
non-increasing order, so index `n-2` is the second smallest). -/
noncomputable def algConn (h2 : 2 ≤ Fintype.card V) : ℝ :=
  (lapH G).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩

/-- Dual degree: mean degree of the neighbours of `v`. -/
noncomputable def dualDegree (v : V) : ℝ :=
  (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / (G.degree v : ℝ)

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW287.wow287`. -/
def spec : Prop :=
  ∀ (hG : G.Connected) (h2 : 2 ≤ Fintype.card V)
    (hC3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hC4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d),
    algConn G h2 ≤ ∑ v, 1 / dualDegree G v

end WoW287
