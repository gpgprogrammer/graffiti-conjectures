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

lemma turanSum_append (A B : List ℕ) : turanSum (A ++ B) = turanSum A + turanSum B := by
  simp [turanSum, List.map_append, List.sum_append]

lemma turanSum_le_of_forall_ge (L : List ℕ) (a : ℕ) (h : ∀ x ∈ L, a ≤ x) :
    turanSum L ≤ (L.length : ℚ) * (1 / ((a : ℚ) + 1)) := by
  induction L with
  | nil => simp [turanSum]
  | cons x t ih =>
    have hx : a ≤ x := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hterm : (1 : ℚ) / ((x : ℚ) + 1) ≤ 1 / ((a : ℚ) + 1) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast Nat.add_le_add_right hx 1
    simp only [turanSum, List.map_cons, List.sum_cons] at ht ⊢
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Key lemma: for every nondecreasing list, turanSum ≤ lowerQuotient. -/
theorem turanSum_le_lowerQuotient : ∀ (L : List ℕ), L.Pairwise (· ≤ ·) →
    turanSum L ≤ (lowerQuotient L : ℚ)
  | [] => by simp [turanSum]
  | a :: t => by
    intro hs
    have hdrop : ((a :: t).drop (1 + a)).Pairwise (· ≤ ·) := hs.sublist (List.drop_sublist _ _)
    have ih := turanSum_le_lowerQuotient ((a :: t).drop (1 + a)) hdrop
    have hge : ∀ x ∈ (a :: t).take (1 + a), a ≤ x := by
      intro x hx
      have hx' : x ∈ a :: t := List.mem_of_mem_take hx
      rcases List.mem_cons.1 hx' with rfl | hxt
      · exact le_refl _
      · exact (List.pairwise_cons.1 hs).1 x hxt
    have htake := turanSum_le_of_forall_ge _ a hge
    have hlen : (((a :: t).take (1 + a)).length : ℚ) ≤ (a : ℚ) + 1 := by
      have : ((a :: t).take (1 + a)).length ≤ 1 + a := List.length_take_le _ _
      have : (((a :: t).take (1 + a)).length : ℚ) ≤ ((1 + a : ℕ) : ℚ) := by exact_mod_cast this
      push_cast at this; linarith
    have hone : turanSum ((a :: t).take (1 + a)) ≤ 1 := by
      calc turanSum ((a :: t).take (1 + a))
          ≤ (((a :: t).take (1 + a)).length : ℚ) * (1 / ((a : ℚ) + 1)) := htake
        _ ≤ ((a : ℚ) + 1) * (1 / ((a : ℚ) + 1)) := by
            apply mul_le_mul_of_nonneg_right hlen; positivity
        _ = 1 := by field_simp
    have hsplit : turanSum (a :: t) =
        turanSum ((a :: t).take (1 + a)) + turanSum ((a :: t).drop (1 + a)) := by
      rw [← turanSum_append, List.take_append_drop]
    rw [hsplit, lowerQuotient.eq_2]
    push_cast
    linarith
termination_by L => L.length
decreasing_by simp

/-- The degree sequence of a finite graph, sorted in nondecreasing order. -/
noncomputable def degreeSeq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List ℕ :=
  (Finset.univ.val.map (fun v => G.degree v)).sort (· ≤ ·)

/-- **WoW 795.** Turan bound Σ 1/(deg v + 1) ≤ lower quotient of the degree sequence. -/
theorem wow795 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v, (1 : ℚ) / ((G.degree v : ℚ) + 1)) ≤ (lowerQuotient (degreeSeq G) : ℚ) := by
  have hs : (degreeSeq G).Pairwise (· ≤ ·) := by unfold degreeSeq; exact Multiset.pairwise_sort _ _
  have key := turanSum_le_lowerQuotient _ hs
  have hsum : turanSum (degreeSeq G) = ∑ v, (1 : ℚ) / ((G.degree v : ℚ) + 1) := by
    unfold turanSum degreeSeq
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
    rfl
  rw [← hsum]; exact key


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW795.wow795`. -/
def spec : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∑ v, (1 : ℚ) / ((G.degree v : ℚ) + 1)) ≤ (lowerQuotient (degreeSeq G) : ℚ)

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec   := by
  unfold spec
  intros
  exact wow795 ..
end WoW795
#print axioms WoW795.wow795

#print axioms WoW795.result
