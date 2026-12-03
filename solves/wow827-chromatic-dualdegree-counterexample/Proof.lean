/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 827 (p. 159, Feb 1996), connected graphs:
    "Chromatic number of G is not more than its average dual degree plus the number of positive eigenvalues."
  Dual degree of v = mean degree of the neighbours of v (defined for vertices of nonzero degree; every vertex
  of a connected graph with n >= 2 has one); eigenvalues are those of the adjacency matrix, and `nPos` counts
  positive eigenvalues WITH multiplicity (counting distinct values instead could only lower the right side).
  COUNTEREXAMPLE: K₈ and K₃ joined by one edge (11 vertices): χ = 8 > 131/22 + 2.
-/
import Mathlib

open Matrix Finset

namespace WoW827

section general
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Dual degree: mean degree of the neighbours of `v`. -/
noncomputable def dualDegree (v : V) : ℝ :=
  (∑ u ∈ H.neighborFinset v, (H.degree u : ℝ)) / (H.degree v : ℝ)

/-- Average dual degree. -/
noncomputable def avgDualDegree : ℝ := (∑ v, dualDegree H v) / (Fintype.card V : ℝ)

omit [Fintype V] [DecidableEq V] in
lemma adj_isHermitian : (H.adjMatrix ℝ).IsHermitian :=
  isHermitian_iff_isSymm.mpr (H.isSymm_adjMatrix)

/-- Number of positive adjacency eigenvalues (with multiplicity). -/
noncomputable def nPos : ℕ := (univ.filter (fun i => 0 < (adj_isHermitian H).eigenvalues i)).card

end general

/-- K₈ on `{0,…,7}`, a triangle on `{8,9,10}`, and the bridge `0 — 8`. -/
def G : SimpleGraph (Fin 11) where
  Adj i j := i ≠ j ∧ ((i.val < 8 ∧ j.val < 8) ∨ (8 ≤ i.val ∧ 8 ≤ j.val) ∨
    (i.val = 0 ∧ j.val = 8) ∨ (i.val = 8 ∧ j.val = 0))
  symm := ⟨fun i j ⟨h, h'⟩ => ⟨Ne.symm h, by omega⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance : DecidableRel G.Adj := fun i j => by
  unfold G; exact inferInstanceAs (Decidable (_ ∧ _))

lemma G_connected : G.Connected := by
  have h0 : ∀ v : Fin 11, G.Reachable 0 v := by
    have a08 : G.Adj 0 8 := by decide
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    all_goals first
      | exact (show G.Adj 0 _ by decide).reachable
      | exact a08.reachable.trans (show G.Adj 8 _ by decide).reachable
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

lemma G_chromaticNumber : G.chromaticNumber = 8 := by
  apply le_antisymm
  · -- explicit 8-colouring
    let c : G.Coloring (Fin 8) := SimpleGraph.Coloring.mk
      (fun v => if h : v.val < 8 then ⟨v.val, h⟩ else ⟨v.val - 7, by omega⟩)
      (by intro u v huv; revert u v; decide)
    exact c.colorable.chromaticNumber_le.trans (by simp)
  · by_contra hlt
    push Not at hlt
    have hcf := SimpleGraph.cliqueFree_of_chromaticNumber_lt (n := 8) (by exact_mod_cast hlt)
    apply hcf ((univ : Finset (Fin 11)).filter (fun v => v.val < 8))
    constructor
    · intro x hx y hy hxy
      simp only [coe_filter, mem_univ, true_and] at hx hy
      exact ⟨hxy, Or.inl ⟨hx, hy⟩⟩
    · decide

lemma G_avgDual : avgDualDegree G = 131 / 22 := by
  have hdeg : ∀ v : Fin 11, G.degree v =
      if v.val = 0 then 8 else if v.val < 8 then 7 else if v.val = 8 then 3 else 2 := by decide
  have hs : ∀ v : Fin 11, (∑ u ∈ G.neighborFinset v, G.degree u) =
      if v.val = 0 then 52 else if v.val < 8 then 50 else if v.val = 8 then 12 else 5 := by decide
  have hdual : ∀ v : Fin 11, dualDegree G v =
      ((if v.val = 0 then 52 else if v.val < 8 then 50 else if v.val = 8 then 12 else 5 : ℕ) : ℝ) /
      ((if v.val = 0 then 8 else if v.val < 8 then 7 else if v.val = 8 then 3 else 2 : ℕ) : ℝ) := by
    intro v; unfold dualDegree; rw [← hdeg v, ← hs v]; push_cast; rfl
  unfold avgDualDegree
  simp only [hdual, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

/-- The quadratic form of `A(G)` is `≤ 0` on vectors whose sums over `{0..7}` and `{8,9,10}` vanish. -/
lemma quad_nonpos (v : Fin 11 → ℝ)
    (h1 : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 = 0) (h2 : v 8 + v 9 + v 10 = 0) :
    v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) ≤ 0 := by
  have hA : ∀ i j : Fin 11, G.adjMatrix ℝ i j = if G.Adj i j then 1 else 0 := fun i j => rfl
  simp only [dotProduct, mulVec, hA, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc]
  simp (config := {decide := true}) only [ite_true, ite_false, one_mul, zero_mul, add_zero, zero_add,
  ]
  have hs1 : (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7) ^ 2 = 0 := by rw [h1]; ring
  have hs2 : (v 8 + v 9 + v 10) ^ 2 = 0 := by rw [h2]; ring
  nlinarith [hs1, hs2, sq_nonneg (v 0 - v 8), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3),
    sq_nonneg (v 4), sq_nonneg (v 5), sq_nonneg (v 6), sq_nonneg (v 7), sq_nonneg (v 9),
    sq_nonneg (v 10)]

lemma G_nPos_le : nPos G ≤ 2 := by
  set hA := adj_isHermitian G
  set P := univ.filter (fun i => 0 < hA.eigenvalues i) with hP
  by_contra hlt
  push Not at hlt
  let b : Fin 11 → Fin 11 → ℝ := fun p => ⇑(hA.eigenvectorBasis p)
  -- coefficient space ↥P → ℝ, map to the two block sums
  let S : (P → ℝ) →ₗ[ℝ] (Fin 11 → ℝ) :=
    { toFun := fun c => ∑ p : P, c p • b p
      map_add' := by intro c d; simp [add_smul, sum_add_distrib]
      map_smul' := by intro r c; simp [smul_smul, smul_sum] }
  let L : (Fin 11 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v => ![v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7, v 8 + v 9 + v 10]
      map_add' := by intro x y; ext i; fin_cases i <;> simp <;> ring
      map_smul' := by intro r x; ext i; fin_cases i <;> simp <;> ring }
  have hdim : Module.finrank ℝ (Fin 2 → ℝ) < Module.finrank ℝ (P → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin]
    have : nPos G = P.card := rfl
    omega
  obtain ⟨c, hcker, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L.comp S) hdim)
  set v := S c with hv
  have hLv : L v = 0 := hcker
  have h1 : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 = 0 := by
    have := congrFun hLv 0; simpa [L] using this
  have h2 : v 8 + v 9 + v 10 = 0 := by
    have := congrFun hLv 1; simpa [L] using this
  have hneg := quad_nonpos v h1 h2
  -- orthonormality of eigenvectors as dot products
  have horth : ∀ p q : Fin 11, b p ⬝ᵥ b q = if p = q then 1 else 0 := by
    intro p q
    have := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) p q
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [b, dotProduct_comm] using this
  have hv' : v = ∑ p : P, c p • b p := rfl
  have hAv : G.adjMatrix ℝ *ᵥ v = ∑ p : P, (c p * hA.eigenvalues p) • b p := by
    rw [hv', mulVec_sum]
    refine sum_congr rfl (fun p _ => ?_)
    rw [mulVec_smul, hA.mulVec_eigenvectorBasis p, smul_smul]
  have hquad : v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v) = ∑ p : P, hA.eigenvalues p * c p ^ 2 := by
    rw [hAv, hv']
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, horth]
    refine sum_congr rfl (fun p _ => ?_)
    rw [sum_eq_single p]
    · simp; ring
    · intro q _ hqp
      simp [hqp]
    · simp
  have hpos : 0 < ∑ p : P, hA.eigenvalues p * c p ^ 2 := by
    obtain ⟨p, hp⟩ : ∃ p, c p ≠ 0 := by
      by_contra h; push Not at h; exact hc0 (funext h)
    have hlam : ∀ q : P, 0 < hA.eigenvalues q := fun q => (mem_filter.1 q.2).2
    apply lt_of_lt_of_le _ (single_le_sum (fun q _ => mul_nonneg (hlam q).le (sq_nonneg _)) (mem_univ p))
    exact mul_pos (hlam p) (by positivity)
  linarith

/-- The counterexample: `G` is connected (`G_connected`), has 11 ≥ 2 vertices, and violates WoW 827.
**WoW 827 is false**, witnessed by `G` (K₈ – K₃ with one bridge, 11 vertices). -/
theorem G_violates : (avgDualDegree G + nPos G : ℝ) < (G.chromaticNumber.toNat : ℝ) := by
  rw [G_chromaticNumber, G_avgDual]
  have := G_nPos_le
  have h : (nPos G : ℝ) ≤ 2 := by exact_mod_cast this
  norm_num; linarith

theorem wow827_false :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      2 ≤ Fintype.card V → H.Connected →
        (H.chromaticNumber.toNat : ℝ) ≤ avgDualDegree H + nPos H := by
  intro h
  have := h (Fin 11) G (by simp) G_connected
  linarith [G_violates]


/-- **WoW 827 is false, witnessed by this specific graph.** The conjecture fails for some connected
graph on at least two vertices, and the 11-vertex graph `G` (K₈ and K₃ joined by one edge) is such a
graph: it is connected and χ(G) = 8 > avgDualDegree G + nPos G. -/
theorem wow827_witness :
    (¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      2 ≤ Fintype.card V → H.Connected →
        (H.chromaticNumber.toNat : ℝ) ≤ avgDualDegree H + nPos H) ∧
    (G.Connected ∧ 2 ≤ Fintype.card (Fin 11) ∧
      (avgDualDegree G + nPos G : ℝ) < (G.chromaticNumber.toNat : ℝ)) := by
  exact ⟨wow827_false, G_connected, by simp, G_violates⟩


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW827.wow827_witness`. -/
def spec : Prop :=
  (¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      2 ≤ Fintype.card V → H.Connected →
        (H.chromaticNumber.toNat : ℝ) ≤ avgDualDegree H + nPos H) ∧
    (G.Connected ∧ 2 ≤ Fintype.card (Fin 11) ∧
      (avgDualDegree G + nPos G : ℝ) < (G.chromaticNumber.toNat : ℝ))

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec := by
  unfold spec
  exact wow827_witness

end WoW827
#print axioms WoW827.wow827_false

#print axioms WoW827.wow827_witness

#print axioms WoW827.result
