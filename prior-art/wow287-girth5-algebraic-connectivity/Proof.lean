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

/-- Quadratic form of the Laplacian on `x = α·1 + β·e_v`. -/
lemma quad_single (v : V) (α β : ℝ) :
    (fun i => α + β * (if i = v then 1 else 0)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ fun i => α + β * (if i = v then 1 else 0))
      = β ^ 2 * G.degree v := by
  have hx : (fun i : V => α + β * (if i = v then 1 else 0)) = α • (1 : V → ℝ) + β • Pi.single v 1 := by
    ext i; by_cases h : i = v <;> simp [h]
  rw [hx, mulVec_add, mulVec_smul, mulVec_smul, G.lapMatrix_mulVec_one_eq_zero (R := ℝ), smul_zero, zero_add]
  have hL : ∀ i, (G.lapMatrix ℝ *ᵥ Pi.single v 1) i =
      (if i = v then (G.degree v : ℝ) else 0) - (if G.Adj i v then 1 else 0) := by
    intro i
    rw [G.lapMatrix_mulVec_apply]
    by_cases h : i = v
    · subst h; simp [Pi.single_apply]
    · simp [h, Pi.single_apply, Finset.sum_ite_eq', SimpleGraph.mem_neighborFinset]
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL, Pi.one_apply, Pi.single_apply]
  have e1 : ∀ i, (α * 1 + β * (if i = v then 1 else 0)) *
      (β * ((if i = v then (G.degree v : ℝ) else 0) - (if G.Adj i v then 1 else 0))) =
      (if i = v then (α + β) * β * G.degree v else 0) - (if G.Adj i v then α * β else 0) := by
    intro i
    by_cases h : i = v
    · subst h; simp; ring
    · by_cases ha : G.Adj i v <;> simp [h, ha]
  simp_rw [e1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have : (∑ i, if G.Adj i v then α * β else 0) = α * β * G.degree v := by
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    have hf : (univ.filter (fun i => G.Adj i v)) = G.neighborFinset v := by
      ext i; simp [G.adj_comm]
    rw [hf, G.card_neighborFinset_eq_degree]; ring
  rw [this]; ring

/-- Fiedler-type bound: `a(G) ≤ n·deg(v)/(n-1)` for every vertex `v`. -/
theorem algConn_le (h2 : 2 ≤ Fintype.card V) (v : V) :
    algConn G h2 ≤ (Fintype.card V : ℝ) * G.degree v / ((Fintype.card V : ℝ) - 1) := by
  classical
  set n := Fintype.card V with hn
  set c : ℝ := (n : ℝ) * G.degree v / ((n : ℝ) - 1) with hc
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  by_contra hlt; push Not at hlt
  set hA := lapH G
  -- at least n-1 eigenvalues exceed c
  let P := univ.filter (fun i : V => c < hA.eigenvalues i)
  have hP : n - 1 ≤ P.card := by
    let e := (Fintype.equivOfCardEq (Fintype.card_fin n)).symm
    have hcard : P.card = (univ.filter (fun k : Fin n => c < hA.eigenvalues₀ k)).card := by
      apply Finset.card_equiv e
      intro i; simp only [P, mem_filter, mem_univ, true_and]; rfl
    rw [hcard]
    have hsub : (univ.filter (fun k : Fin n => k.val ≤ n - 2)) ⊆ univ.filter (fun k : Fin n => c < hA.eigenvalues₀ k) := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      have := hA.eigenvalues₀_antitone (show k ≤ ⟨n - 2, by omega⟩ from hk)
      exact lt_of_lt_of_le hlt this
    have hc2 : (univ.filter (fun k : Fin n => k.val ≤ n - 2)).card = n - 1 := by
      have : (univ.filter (fun k : Fin n => k.val ≤ n - 2)) = (Iic (⟨n - 2, by omega⟩ : Fin n)) := by
        ext k; simp [Fin.le_def]
      rw [this, Fin.card_Iic]; simp; omega
    have := card_le_card hsub; omega
  -- a second vertex u0 ≠ v
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 ≠ v := by
    by_contra h; push Not at h
    have : n ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => (h a).trans (h b).symm)
    omega
  let b : V → V → ℝ := fun p => ⇑(hA.eigenvectorBasis p)
  let W := (univ.erase v).erase u0
  let S : (P → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun cc => ∑ p : P, cc p • b p
      map_add' := by intro x y; simp [add_smul, sum_add_distrib]
      map_smul' := by intro r x; simp [smul_smul, smul_sum] }
  let L : (V → ℝ) →ₗ[ℝ] (W → ℝ) :=
    { toFun := fun x w => x w - x u0
      map_add' := by intro x y; ext w; simp; ring
      map_smul' := by intro r x; ext w; simp; ring }
  have hW : W.card = n - 2 := by
    rw [card_erase_of_mem, card_erase_of_mem (mem_univ _), card_univ]
    · omega
    · exact mem_erase.2 ⟨hu0, mem_univ _⟩
  have hdim : Module.finrank ℝ (W → ℝ) < Module.finrank ℝ (P → ℝ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; omega
  obtain ⟨cc, hcc, hcc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L.comp S) hdim)
  set x := S cc with hx
  have hx' : x = ∑ p : P, cc p • b p := rfl
  have hLx : L x = 0 := hcc
  -- x is constant off v
  set α := x u0
  set β := x v - x u0
  have hxform : x = fun i => α + β * (if i = v then 1 else 0) := by
    ext i
    by_cases hiv : i = v
    · subst hiv; simp [α, β]
    · by_cases hiu : i = u0
      · subst hiu; simp [hiv, α]
      · have hw : i ∈ W := mem_erase.2 ⟨hiu, mem_erase.2 ⟨hiv, mem_univ _⟩⟩
        have := congrFun hLx ⟨i, hw⟩
        simp [L] at this
        simp [hiv, α]; linarith
  -- orthonormality
  have horth : ∀ p q : V, b p ⬝ᵥ b q = if p = q then 1 else 0 := by
    intro p q
    have := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) p q
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [b, dotProduct_comm] using this
  have hAx : G.lapMatrix ℝ *ᵥ x = ∑ p : P, (cc p * hA.eigenvalues p) • b p := by
    rw [hx', mulVec_sum]
    refine sum_congr rfl (fun p _ => ?_)
    rw [mulVec_smul, hA.mulVec_eigenvectorBasis p, smul_smul]
  have hquad : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = ∑ p : P, hA.eigenvalues p * cc p ^ 2 := by
    rw [hAx, hx']
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, horth]
    refine sum_congr rfl (fun p _ => ?_)
    rw [sum_eq_single p]
    · simp; ring
    · intro q _ hqp; simp [hqp]
    · simp
  have hnorm : x ⬝ᵥ x = ∑ p : P, cc p ^ 2 := by
    rw [hx']
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, horth]
    refine sum_congr rfl (fun p _ => ?_)
    rw [sum_eq_single p]
    · simp; ring
    · intro q _ hqp; simp [hqp]
    · simp
  -- strict: quadratic form > c * |x|^2
  have hstrict : c * (x ⬝ᵥ x) < x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    rw [hquad, hnorm, mul_sum]
    obtain ⟨p, hp⟩ : ∃ p, cc p ≠ 0 := by by_contra h; push Not at h; exact hcc0 (funext h)
    apply Finset.sum_lt_sum
    · intro q _
      have : c < hA.eigenvalues q := (mem_filter.1 q.2).2
      nlinarith [sq_nonneg (cc q)]
    · exact ⟨p, mem_univ _, by
        have : c < hA.eigenvalues p := (mem_filter.1 p.2).2
        have : 0 < cc p ^ 2 := by positivity
        nlinarith⟩
  -- but the quadratic form equals β² deg v and c·|x|² ≥ β² deg v
  rw [hxform, quad_single] at hstrict
  have hxx : (fun i => α + β * (if i = v then 1 else 0)) ⬝ᵥ (fun i => α + β * (if i = v then 1 else 0))
      = ((n : ℝ) - 1) * α ^ 2 + (α + β) ^ 2 := by
    simp only [dotProduct]
    have : ∀ i, (α + β * (if i = v then 1 else 0)) * (α + β * (if i = v then 1 else 0)) =
        α ^ 2 + (if i = v then (2 * α * β + β ^ 2) else 0) := by
      intro i; by_cases h : i = v <;> simp [h] <;> ring
    simp_rw [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
    ring
  rw [hxx] at hstrict
  have hdeg : (0 : ℝ) ≤ G.degree v := by positivity
  have key : c * (((n : ℝ) - 1) * α ^ 2 + (α + β) ^ 2) - β ^ 2 * G.degree v
      = G.degree v / ((n : ℝ) - 1) * ((n : ℝ) * α + β) ^ 2 := by
    rw [hc]; field_simp; ring
  have : 0 ≤ G.degree v / ((n : ℝ) - 1) * ((n : ℝ) * α + β) ^ 2 := by positivity
  linarith

omit [DecidableEq V] in
/-- Girth ≥ 5 (no triangles, no 4-cycles) and minimum degree ≥ 1: `n ≥ 1 + Δ·δ`. -/
lemma count_bound
    (hC3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hC4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (v : V) (hδ : ∀ u, G.minDegree ≤ G.degree u) :
    1 + G.degree v * G.minDegree ≤ Fintype.card V + G.degree v * 0 := by
  classical
  set N := G.neighborFinset v
  let A : V → Finset V := fun u => (G.neighborFinset u).erase v
  have hdisj : (N : Set V).PairwiseDisjoint A := by
    intro u hu u' hu' huu'
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    simp only [A, mem_erase, SimpleGraph.mem_neighborFinset] at hw hw'
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).1 hu
    have hvu' : G.Adj v u' := (G.mem_neighborFinset v u').1 hu'
    rcases hC4 v u w u' hvu hw.2 hw'.2.symm hvu'.symm with h | h
    · exact hw.1 h.symm
    · exact huu' h
  have hNA : ∀ u ∈ N, Disjoint N (A u) := by
    intro u hu
    rw [Finset.disjoint_left]; intro w hwN hwA
    simp only [A, mem_erase, SimpleGraph.mem_neighborFinset] at hwA
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).1 hu
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).1 hwN
    exact hC3 v u w hvu hwA.2 hvw
  have hvN : v ∉ N := by simp [N]
  have hvA : v ∉ N.biUnion A := by simp [A]
  have hNB : Disjoint N (N.biUnion A) := by
    rw [Finset.disjoint_biUnion_right]; exact hNA
  have hcardA : ∀ u ∈ N, G.minDegree - 1 ≤ (A u).card := by
    intro u hu
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).1 hu
    rw [card_erase_of_mem ((G.mem_neighborFinset u v).2 hvu.symm), G.card_neighborFinset_eq_degree]
    have := hδ u; omega
  have hB : N.card * (G.minDegree - 1) ≤ (N.biUnion A).card := by
    rw [card_biUnion hdisj]
    calc N.card * (G.minDegree - 1) = ∑ _u ∈ N, (G.minDegree - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ N, (A u).card := sum_le_sum hcardA
  have hU : (insert v (N ∪ N.biUnion A)).card ≤ Fintype.card V := card_le_univ _
  rw [card_insert_of_notMem (by simp [hvN, hvA]), card_union_of_disjoint hNB] at hU
  have hNc : N.card = G.degree v := G.card_neighborFinset_eq_degree v
  rw [hNc] at hB hU
  rcases Nat.eq_zero_or_pos G.minDegree with h0 | hpos
  · rw [h0]; omega
  · have : G.degree v * G.minDegree = G.degree v + G.degree v * (G.minDegree - 1) := by
      cases h : G.minDegree with
      | zero => omega
      | succ k => simp [Nat.mul_succ]; ring
    omega

omit [DecidableEq V] in
lemma dual_le (v : V) (hv : 0 < G.degree v) : dualDegree G v ≤ G.maxDegree := by
  unfold dualDegree
  have hd : (0 : ℝ) < G.degree v := by exact_mod_cast hv
  rw [div_le_iff₀ hd]
  calc (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) ≤ ∑ _u ∈ G.neighborFinset v, (G.maxDegree : ℝ) :=
        sum_le_sum fun u _ => by exact_mod_cast G.degree_le_maxDegree u
    _ = G.maxDegree * G.degree v := by rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]; ring

omit [DecidableEq V] in
lemma dual_pos (v : V) (hdeg : ∀ u, 0 < G.degree u) : 0 < dualDegree G v := by
  unfold dualDegree
  have hd : (0 : ℝ) < G.degree v := by exact_mod_cast hdeg v
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).1 (hdeg v)
  have : (0 : ℝ) < ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) :=
    Finset.sum_pos (fun u _ => by exact_mod_cast hdeg u) ⟨w, (G.mem_neighborFinset v w).2 hw⟩
  positivity

/-- **WoW 287.** For a connected graph with `n ≥ 2` vertices and girth at least 5 (no 3-cycles, no 4-cycles):
the second smallest Laplacian eigenvalue is at most the sum of the inverses of the dual degrees. -/
theorem wow287 (hG : G.Connected) (h2 : 2 ≤ Fintype.card V)
    (hC3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hC4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d) :
    algConn G h2 ≤ ∑ v, 1 / dualDegree G v := by
  classical
  set n := Fintype.card V with hn
  have hdeg : ∀ u : V, 0 < G.degree u := by
    intro u
    obtain ⟨x, hx⟩ : ∃ x, x ≠ u := by
      by_contra h; push Not at h
      have : n ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => (h a).trans (h b).symm)
      omega
    obtain ⟨p⟩ := hG.preconnected u x
    cases p with
    | nil => exact absurd rfl hx
    | cons h _ => exact (G.degree_pos_iff_exists_adj u).2 ⟨_, h⟩
  have : Nonempty V := hG.nonempty
  obtain ⟨vmin, hvmin⟩ := G.exists_minimal_degree_vertex
  obtain ⟨vmax, hvmax⟩ := G.exists_maximal_degree_vertex
  have hδ : ∀ u, G.minDegree ≤ G.degree u := fun u => G.minDegree_le_degree u
  have hcount := count_bound G hC3 hC4 vmax hδ
  rw [← hvmax] at hcount
  -- a(G) ≤ n δ / (n - 1)
  have ha := algConn_le G h2 vmin
  rw [← hvmin] at ha
  have hΔpos : 0 < G.maxDegree := by rw [hvmax]; exact hdeg vmax
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hΔr : (0 : ℝ) < G.maxDegree := by exact_mod_cast hΔpos
  -- n/Δ ≤ Σ 1/dual
  have hsum : (n : ℝ) / G.maxDegree ≤ ∑ v, 1 / dualDegree G v := by
    calc (n : ℝ) / G.maxDegree = ∑ _v : V, 1 / (G.maxDegree : ℝ) := by
          rw [sum_const, card_univ, nsmul_eq_mul]; ring
      _ ≤ ∑ v, 1 / dualDegree G v := by
          apply sum_le_sum; intro v _
          exact one_div_le_one_div_of_le (dual_pos G v hdeg) (dual_le G v (hdeg v))
  -- n δ/(n-1) ≤ n/Δ  ⟸  Δ δ ≤ n - 1
  have hcnt : (G.maxDegree : ℝ) * G.minDegree ≤ (n : ℝ) - 1 := by
    have : G.maxDegree * G.minDegree + 1 ≤ n := by omega
    have : ((G.maxDegree * G.minDegree + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  have hmid : (n : ℝ) * G.minDegree / ((n : ℝ) - 1) ≤ (n : ℝ) / G.maxDegree := by
    rw [div_le_div_iff₀ hn1 hΔr]
    have hn0 : (0 : ℝ) ≤ n := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hcnt hn0]
  linarith


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW287.wow287`. -/
def spec : Prop :=
  ∀ (hG : G.Connected) (h2 : 2 ≤ Fintype.card V)
    (hC3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hC4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d),
    algConn G h2 ≤ ∑ v, 1 / dualDegree G v

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec (V := V) G := by
  unfold spec
  intros
  apply wow287
  all_goals assumption

end WoW287
#print axioms WoW287.algConn_le
#print axioms WoW287.wow287

#print axioms WoW287.result
