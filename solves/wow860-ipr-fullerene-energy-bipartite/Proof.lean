/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 860 (p. 193, ~1996):
    "The sum of positive eigenvalues of an IP isomer G is not more than −1 + the number of
     vertices in a largest bipartite subgraph of G."
  (IP isomer = fullerene with isolated pentagons; largest bipartite subgraph = largest induced
   bipartite subgraph; eigenvalues of the adjacency matrix.)

  This file formalizes the ANALYTIC STEP of the proof, CONDITIONAL on the Faria–Klein–Stehlík
  theorem (L. Faria, S. Klein, M. Stehlík, "Odd cycle transversals and independent sets in
  fullerene graphs", SIAM J. Discrete Math. 26 (2012); arXiv:1203.3912): every fullerene on n
  vertices can be made bipartite by deleting at most √(12n/5) edges.  The FKS conclusion for the
  given graph is an explicit hypothesis `hFKS` (not an axiom).  McClelland's bound
  E(G) ≤ √(2mn) is PROVED here (Cauchy–Schwarz + trace(A²) = 2m), not assumed.
  The only property of IPR fullerenes used besides FKS is that they are cubic (3-regular);
  the analytic step holds for all fullerenes with n ≥ 142, IPR or not.

  The remaining finite part (all IPR fullerenes with 60 ≤ n ≤ 140) is a computer sweep
  (buckygen + eigenvalues + ILP) and is NOT formalized.
-/
import Mathlib

open Finset Matrix

namespace WoW860

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma adj_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] : (G.adjMatrix ℝ).IsHermitian :=
  isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix

/-- Sum of the positive adjacency eigenvalues (with multiplicity). -/
noncomputable def posEigSum (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i ∈ univ.filter (fun i => 0 < (adj_isHermitian G).eigenvalues i),
    (adj_isHermitian G).eigenvalues i

open scoped Classical in
/-- Order of a largest induced bipartite subgraph. -/
noncomputable def bipNum (G : SimpleGraph V) : ℕ :=
  ((univ : Finset (Finset V)).filter
    (fun s => ∃ c : V → Fin 2, ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y)).sup card

/-- Conclusion of the Faria–Klein–Stehlík theorem for `G`: deleting at most `√(12n/5)` edges
makes `G` bipartite. -/
def FKSConclusion (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ F : Finset (Sym2 V), F ⊆ G.edgeFinset ∧ (#F : ℝ) ≤ Real.sqrt (12 * Fintype.card V / 5) ∧
    (G.deleteEdges (F : Set (Sym2 V))).Colorable 2

/-! ### Sum of squares of eigenvalues = trace(A²) -/

lemma sum_sq_eigenvalues (A : Matrix V V ℝ) (hA : A.IsHermitian) :
    ∑ i, hA.eigenvalues i ^ 2 = (A * A).trace := by
  conv_rhs => rw [hA.spectral_theorem, ← map_mul, Unitary.conjStarAlgAut_apply, trace_mul_comm,
    ← mul_assoc, Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
  simp [sq]

/-- **McClelland-type bound** for the positive eigenvalue sum: `4 P² ≤ n · Σ deg`. -/
lemma posEigSum_sq_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * posEigSum G ^ 2 ≤ Fintype.card V * ∑ v, (G.degree v : ℝ) := by
  set hA := adj_isHermitian G
  set e := hA.eigenvalues
  have htr : ∑ i, e i = 0 := by
    have h := hA.trace_eq_sum_eigenvalues
    rw [SimpleGraph.trace_adjMatrix] at h
    simpa using h.symm
  have hsq : ∑ i, e i ^ 2 = ∑ v, (G.degree v : ℝ) := by
    rw [sum_sq_eigenvalues _ hA, Matrix.trace]
    simp only [SimpleGraph.adjMatrix_mul_self_apply_self, Matrix.diag_apply]
  -- Σ|λ| = 2P
  have habs : ∑ i, |e i| = 2 * posEigSum G := by
    have h1 := sum_filter_add_sum_filter_not univ (fun i => 0 < e i) e
    have h2 := sum_filter_add_sum_filter_not univ (fun i => 0 < e i) (fun i => |e i|)
    have h3 : ∑ i ∈ univ.filter (fun i => 0 < e i), |e i| =
        ∑ i ∈ univ.filter (fun i => 0 < e i), e i :=
      sum_congr rfl fun i hi => abs_of_pos (mem_filter.1 hi).2
    have h4 : ∑ i ∈ univ.filter (fun i => ¬ 0 < e i), |e i| =
        -∑ i ∈ univ.filter (fun i => ¬ 0 < e i), e i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi => abs_of_nonpos (not_lt.1 (mem_filter.1 hi).2)
    unfold posEigSum
    linarith
  have hcs : (∑ i, |e i|) ^ 2 ≤ #(univ : Finset V) * ∑ i, |e i| ^ 2 := sq_sum_le_card_mul_sum_sq
  simp only [sq_abs, hsq, habs, card_univ] at hcs
  nlinarith [hcs]

lemma posEigSum_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ posEigSum G :=
  sum_nonneg fun _ hi => (mem_filter.1 hi).2.le

/-! ### From an edge bipartization to an induced bipartite subgraph -/

open scoped Classical in
lemma le_bipNum (G : SimpleGraph V) (s : Finset V) (c : V → Fin 2)
    (hc : ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y) : #s ≤ bipNum G :=
  le_sup (f := card) (mem_filter.2 ⟨mem_univ _, c, hc⟩)

omit [Fintype V] [DecidableEq V] in
lemma out_fst_mem (e : Sym2 V) : (Quot.out e : V × V).1 ∈ e := by
  have h : Quot.mk (Sym2.Rel V) (Quot.out e) = e := Quot.out_eq (r := Sym2.Rel V) e
  have h2 : (Quot.out e : V × V).1 ∈ Quot.mk (Sym2.Rel V) (Quot.out e) := Sym2.mem_mk_left _ _
  rwa [h] at h2

lemma bipNum_ge_of_deleteEdges (G : SimpleGraph V) (F : Finset (Sym2 V))
    (hcol : (G.deleteEdges (F : Set (Sym2 V))).Colorable 2) :
    Fintype.card V - #F ≤ bipNum G := by
  obtain ⟨c⟩ := hcol
  set X := F.image (fun e => (Quot.out e : V × V).1)
  have hX : #X ≤ #F := card_image_le
  have hs : Fintype.card V - #F ≤ #(univ \ X) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega
  refine hs.trans (le_bipNum G _ c fun x hx y hy hxy => c.valid ?_)
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨hxy, fun hF => ?_⟩
  have hmem : (Quot.out (s(x, y) : Sym2 V)).1 ∈ X := mem_image.2 ⟨_, hF, rfl⟩
  have h1 : (Quot.out (s(x, y) : Sym2 V)).1 = x ∨ (Quot.out (s(x, y) : Sym2 V)).1 = y :=
    Sym2.mem_iff.1 (out_fst_mem _)
  rcases h1 with h | h
  · exact (mem_sdiff.1 hx).2 (h ▸ hmem)
  · exact (mem_sdiff.1 hy).2 (h ▸ hmem)

/-! ### The arithmetic step -/

/-- For `n ≥ 142` and any natural `k` with `5k² ≤ 12n`: `k + 1 ≤ n` and `3n² ≤ 4(n - k - 1)²`. -/
lemma arith (n k : ℕ) (hn : 142 ≤ n) (hk : 5 * k ^ 2 ≤ 12 * n) :
    k + 1 ≤ n ∧ 3 * n ^ 2 ≤ 4 * (n - k - 1) ^ 2 := by
  by_cases hbig : 200 ≤ n
  · have hkn : 100 * k ≤ 12 * n := by nlinarith
    refine ⟨by omega, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ n by omega)
    have hm : k + 1 + m - k - 1 = m := by omega
    rw [hm]
    nlinarith
  · push Not at hbig
    have hk60 : k < 60 := by nlinarith
    have key : ∀ n < 200, 142 ≤ n → ∀ k < 60, 5 * k ^ 2 ≤ 12 * n →
        k + 1 ≤ n ∧ 3 * n ^ 2 ≤ 4 * (n - k - 1) ^ 2 := by decide +kernel
    exact key n hbig hn k hk60 hk

/-- **WoW 860, analytic step, conditional on Faria–Klein–Stehlík.**  If `G` is cubic with
`n ≥ 142` vertices and `G` satisfies the FKS conclusion (true for every fullerene, in particular every IPR
fullerene, by FKS 2012), then the sum of the positive adjacency eigenvalues is at most `b(G) - 1`. -/
theorem wow860_of_FKS (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3)
    (hn : 142 ≤ Fintype.card V) (hFKS : FKSConclusion G) :
    posEigSum G ≤ (bipNum G : ℝ) - 1 := by
  obtain ⟨F, -, hF, hcol⟩ := hFKS
  set n := Fintype.card V
  set k := #F
  have hb := bipNum_ge_of_deleteEdges G F hcol
  -- 5k² ≤ 12n from k ≤ √(12n/5)
  have hk : 5 * k ^ 2 ≤ 12 * n := by
    have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h1 : (k : ℝ) ^ 2 ≤ 12 * n / 5 := by
      calc (k : ℝ) ^ 2 ≤ Real.sqrt (12 * n / 5) ^ 2 := pow_le_pow_left₀ h0 hF 2
        _ = 12 * n / 5 := Real.sq_sqrt (by positivity)
    have : (5 * k ^ 2 : ℝ) ≤ 12 * n := by linarith
    exact_mod_cast this
  obtain ⟨hkn, harith⟩ := arith n k hn hk
  -- McClelland: 4P² ≤ n · 3n
  have hP := posEigSum_sq_le G
  have hdeg : ∑ v, (G.degree v : ℝ) = 3 * n := by
    simp [hcubic.degree_eq, n, mul_comm]
  rw [hdeg] at hP
  have hP0 := posEigSum_nonneg G
  have hb' : ((n - k : ℕ) : ℝ) ≤ bipNum G := by exact_mod_cast hb
  have hcast : ((n - k - 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - k)]; simp
  have harith' : (3 : ℝ) * n ^ 2 ≤ 4 * (((n - k : ℕ) : ℝ) - 1) ^ 2 := by
    rw [← hcast]; exact_mod_cast harith
  have hnk : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) - 1 := by rw [← hcast]; positivity
  nlinarith

/-- The statement proved (conditional analytic step of WoW 860). -/
def spec : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → 142 ≤ Fintype.card V → FKSConclusion G →
    posEigSum G ≤ (bipNum G : ℝ) - 1

theorem result : spec := fun _ _ _ G _ h1 h2 h3 => wow860_of_FKS G h1 h2 h3

end WoW860

#print axioms WoW860.wow860_of_FKS
#print axioms WoW860.result
