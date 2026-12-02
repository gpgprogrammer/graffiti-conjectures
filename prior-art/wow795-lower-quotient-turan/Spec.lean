/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 795 (p. 145):
    "The lower quotient of the degree sequence is not less than the Turan bound. (69, 794.)"

  WoW 794: for a nondecreasing integer sequence v = v₀ … vₙ, the derived sequence v* deletes the
  first 1 + v₀ terms (or all of them if there are fewer). The lower quotient is the number of
  iterations until the sequence is empty.
  WoW 69 (p. 35): the Turan bound is Σᵢ 1/(dᵢ + 1), with dᵢ the degree of the i-th vertex.
-/
import Mathlib

namespace WoW795

/-- Lower quotient (WoW 794): the number of iterations of `derived` until the list is empty. -/
def lowerQuotient : List ℕ → ℕ
  | [] => 0
  | a :: t => 1 + lowerQuotient ((a :: t).drop (1 + a))
termination_by l => l.length
decreasing_by simp

/-- Turan bound term sum for a list of degrees. -/
noncomputable def turanSum (L : List ℕ) : ℚ := (L.map (fun d : ℕ => (1 : ℚ) / ((d : ℚ) + 1))).sum

/-- The degree sequence of a finite graph, sorted in nondecreasing order. -/
noncomputable def degreeSeq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List ℕ :=
  (Finset.univ.val.map (fun v => G.degree v)).sort (· ≤ ·)

set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW795.wow795`. -/
def spec : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∑ v, (1 : ℚ) / ((G.degree v : ℚ) + 1)) ≤ (lowerQuotient (degreeSeq G) : ℚ)

end WoW795
