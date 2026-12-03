/-
  Graffiti, "Written on the Wall" (S. Fajtlowicz), conjecture 291 (p. 79, girth >= 5 section):
    "If girth is >= 5 then the scope of positive eigenvalues <= size / mean gravity."
  scope = largest minus smallest positive adjacency eigenvalue; size = number of edges;
  Gravity(u,v) = deg(u) deg(v) / ((n-1) dist(u,v)) (WoW 348), mean over ordered pairs of distinct vertices.
  Girth >= 5: no 3-cycles and no 4-cycles (adjacency form).
  NO connectedness hypothesis: the theorem holds for every finite simple graph of girth >= 5. For a
  disconnected graph the gravity of a pair in different components is 0, exactly as in WoW 348
  ("0 if u and v are in different components"); Lean's dist = 0 and x / 0 = 0 give the same value.
  (WoW p. 2 restricts distance conjectures to connected graphs; this statement covers both readings.)
  Normalisation: mean gravity divides by n(n-1) (distinct pairs). The n^2 "mean matrix entry" reading
  gives a smaller mean, hence a larger right-hand side, so this statement implies that reading.
  n >= 2 only excludes K1, which has no positive eigenvalue (the statement is empty there).
-/
import Mathlib

open Matrix Finset

namespace WoW291

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
lemma adjH : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix (R := ℝ)

/-- Adjacency eigenvalues (with multiplicity). -/
noncomputable def eig : V → ℝ := (adjH G).eigenvalues

noncomputable def gravity (u v : V) : ℝ :=
  ((G.degree u : ℝ) * (G.degree v : ℝ)) / (((Fintype.card V : ℝ) - 1) * (G.dist u v : ℝ))

noncomputable def meanGravity : ℝ :=
  (∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- Size = number of edges. -/
def size : ℕ := G.edgeFinset.card

omit [DecidableEq V] in
/-- Girth ≥ 5: for every `v`, `Σ_{w ~ v} deg w ≤ n - 1`. -/
lemma sum_nbr_deg_le
    (hC3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hC4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d) (v : V) :
    ∑ w ∈ G.neighborFinset v, G.degree w ≤ Fintype.card V - 1 := by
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
    exact hC3 v u w ((G.mem_neighborFinset v u).1 hu) hwA.2 ((G.mem_neighborFinset v w).1 hwN)
  have hvN : v ∉ N := by simp [N]
  have hvA : v ∉ N.biUnion A := by simp [A]
  have hNB : Disjoint N (N.biUnion A) := by rw [Finset.disjoint_biUnion_right]; exact hNA
  have hU : (insert v (N ∪ N.biUnion A)).card ≤ Fintype.card V := card_le_univ _
  rw [card_insert_of_notMem (by simp [hvN, hvA]), card_union_of_disjoint hNB, card_biUnion hdisj] at hU
  have hA : ∀ u ∈ N, (A u).card + 1 = G.degree u := by
    intro u hu
    rw [card_erase_of_mem ((G.mem_neighborFinset u v).2 ((G.mem_neighborFinset v u).1 hu).symm),
      G.card_neighborFinset_eq_degree]
    have : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).2 ⟨v, ((G.mem_neighborFinset v u).1 hu).symm⟩
    omega
  have : ∑ w ∈ N, G.degree w = ∑ w ∈ N, (A w).card + N.card := by
    rw [← sum_congr rfl hA, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  omega

/-- Every adjacency eigenvalue satisfies `λ² ≤ max_v Σ_{w~v} deg w`. -/
lemma eig_sq_le (B : ℕ) (hB : ∀ v, ∑ w ∈ G.neighborFinset v, G.degree w ≤ B) (i : V) :
    eig G i ^ 2 ≤ B := by
  classical
  set hA := adjH G
  set x : V → ℝ := ⇑(hA.eigenvectorBasis i)
  have hx : G.adjMatrix ℝ *ᵥ x = eig G i • x := hA.mulVec_eigenvectorBasis i
  have hx0 : x ≠ 0 := by
    intro h
    have := (hA.eigenvectorBasis).orthonormal.1 i
    have h' : hA.eigenvectorBasis i = 0 := by
      ext k; exact congrFun h k
    rw [h', norm_zero] at this; exact zero_ne_one this
  have : Nonempty V := ⟨i⟩
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image univ (fun k => |x k|) univ_nonempty
  have hxv : 0 < |x v| := by
    by_contra h; push Not at h
    apply hx0; ext k
    have := hv k (mem_univ _); have : |x k| = 0 := le_antisymm (this.trans h) (abs_nonneg _)
    simpa using this
  -- (A (A x)) v = λ² x v
  have h2 : (G.adjMatrix ℝ *ᵥ (G.adjMatrix ℝ *ᵥ x)) v = eig G i ^ 2 * x v := by
    rw [hx, mulVec_smul, hx]; simp [sq, mul_assoc]
  -- bound the left side
  have hrow : ∀ w, |(G.adjMatrix ℝ *ᵥ x) w| ≤ G.degree w * |x v| := by
    intro w
    rw [G.adjMatrix_mulVec_apply]
    calc |∑ u ∈ G.neighborFinset w, x u| ≤ ∑ u ∈ G.neighborFinset w, |x u| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ G.neighborFinset w, |x v| := sum_le_sum (fun u _ => hv u (mem_univ _))
      _ = G.degree w * |x v| := by rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
  have hbound : |(G.adjMatrix ℝ *ᵥ (G.adjMatrix ℝ *ᵥ x)) v| ≤ (B : ℝ) * |x v| := by
    rw [G.adjMatrix_mulVec_apply]
    calc |∑ w ∈ G.neighborFinset v, (G.adjMatrix ℝ *ᵥ x) w|
        ≤ ∑ w ∈ G.neighborFinset v, |(G.adjMatrix ℝ *ᵥ x) w| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) * |x v| := sum_le_sum (fun w _ => hrow w)
      _ = (∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)) * |x v| := by rw [sum_mul]
      _ ≤ (B : ℝ) * |x v| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact_mod_cast hB v
  rw [h2, abs_mul, abs_of_nonneg (sq_nonneg _)] at hbound
  exact le_of_mul_le_mul_right hbound hxv

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma dist_le_card_sub_one (hG : G.Connected) (u v : V) : G.dist u v ≤ Fintype.card V - 1 := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have := (p.isPath_of_length_eq_dist hp).length_lt
  omega

lemma sum_offDiag_mul (f : V → ℝ) :
    ∑ p ∈ (univ : Finset V).offDiag, f p.1 * f p.2 = (∑ v, f v) ^ 2 - ∑ v, f v ^ 2 := by
  have h1 : ∑ p ∈ (univ : Finset V) ×ˢ (univ : Finset V), f p.1 * f p.2 = (∑ v, f v) ^ 2 := by
    rw [sum_product, sq, sum_mul_sum]
  have h2 : ∑ p ∈ (univ : Finset V).diag, f p.1 * f p.2 = ∑ v, f v ^ 2 := by
    rw [Finset.diag, sum_map]; simp [sq, Function.diag]
  have h3 := Finset.sum_union (f := fun p : V × V => f p.1 * f p.2)
    (Finset.disjoint_diag_offDiag (s := (univ : Finset V)))
  rw [Finset.diag_union_offDiag] at h3
  linarith

/-- **WoW 291.** For every finite simple graph (connected or not) with `n ≥ 2` vertices and girth ≥ 5, any two positive adjacency
eigenvalues differ by at most `size / mean gravity` (so the scope of the positive eigenvalues is at most that). -/
theorem wow291 (h2 : 2 ≤ Fintype.card V)
    (hC3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hC4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (i j : V) (hi : 0 < eig G i) (hj : 0 < eig G j) :
    eig G i - eig G j ≤ (size G : ℝ) / meanGravity G := by
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn2 : (2 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast h2
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hN : (0 : ℝ) < n * (n - 1) := by nlinarith
  set S : ℝ := ∑ v, (G.degree v : ℝ) with hS
  have hSm : S = 2 * (size G : ℝ) := by
    rw [hS, size]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  -- Σ d² ≤ n(n-1) via girth
  have hnb := sum_nbr_deg_le G hC3 hC4
  have hsq : ∑ v, (G.degree v : ℝ) ^ 2 ≤ n * (n - 1) := by
    have hdc : ∑ v, (G.degree v : ℝ) ^ 2 = ∑ v, ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) := by
      have : ∀ v, ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) = ∑ w, if G.Adj v w then (G.degree w : ℝ) else 0 := by
        intro v; rw [← Finset.sum_filter]; congr 1; ext w; simp
      simp_rw [this]; rw [Finset.sum_comm]
      refine sum_congr rfl (fun w _ => ?_)
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, sq]
      congr 1
      have hf : (univ.filter (fun v => G.Adj v w)) = G.neighborFinset w := by ext v; simp [G.adj_comm]
      rw [hf, G.card_neighborFinset_eq_degree]
    rw [hdc]
    calc ∑ v, ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) ≤ ∑ _v : V, (n - 1) := by
          apply sum_le_sum; intro v _
          have : ((∑ w ∈ G.neighborFinset v, G.degree w : ℕ) : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
            exact_mod_cast hnb v
          push_cast at this; rw [Nat.cast_sub (by omega)] at this; simpa [hn_def] using this
      _ = n * (n - 1) := by simp [hn_def]; ring
  -- eigenvalue bound λ² ≤ n - 1
  have hlam2 : eig G i ^ 2 ≤ n - 1 := by
    have := eig_sq_le G (Fintype.card V - 1) hnb i
    rw [Nat.cast_sub (by omega)] at this; simpa [hn_def] using this
  -- mean gravity bound
  have hgrav : ∀ p ∈ (univ : Finset V).offDiag,
      gravity G p.1 p.2 ≤ ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)) / (n - 1) := by
    intro p hp
    by_cases hd0 : G.dist p.1 p.2 = 0
    · -- different components: the gravity entry is 0 (WoW 348), and Lean's x / 0 = 0 agrees
      have : gravity G p.1 p.2 = 0 := by unfold gravity; simp [hd0]
      rw [this]; positivity
    have hd : (1 : ℝ) ≤ (G.dist p.1 p.2 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
    unfold gravity
    apply div_le_div_of_nonneg_left (by positivity) hn1
    nlinarith
  have hCS : S ^ 2 ≤ n * ∑ v, (G.degree v : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => (G.degree v : ℝ))
    simpa [hS, hn_def] using this
  have hsumg : (∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2) ≤ (S ^ 2 - S ^ 2 / n) / (n - 1) := by
    calc _ ≤ ∑ p ∈ (univ : Finset V).offDiag, ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)) / (n - 1) :=
          sum_le_sum hgrav
      _ = (∑ p ∈ (univ : Finset V).offDiag, (G.degree p.1 : ℝ) * (G.degree p.2 : ℝ)) / (n - 1) := by
          rw [Finset.sum_div]
      _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ hn1.le
          rw [sum_offDiag_mul (fun v => (G.degree v : ℝ))]
          have hn0 : 0 < n := by linarith
          have : S ^ 2 / n ≤ ∑ v, (G.degree v : ℝ) ^ 2 := by rw [div_le_iff₀ hn0]; linarith
          linarith
  -- positivity of mean gravity: there is an edge
  -- a positive eigenvalue forces an edge (with no edges every eigenvalue is 0)
  obtain ⟨a, b, hab⟩ : ∃ a b, G.Adj a b := by
    by_contra h; push Not at h
    have h0 : ∀ v, ∑ w ∈ G.neighborFinset v, G.degree w ≤ 0 := by
      intro v
      have : G.neighborFinset v = ∅ := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]; exact h v w
      simp [this]
    have := eig_sq_le G 0 h0 i
    simp at this
    nlinarith
  have hgpos : 0 < ∑ p ∈ (univ : Finset V).offDiag, gravity G p.1 p.2 := by
    apply Finset.sum_pos'
    · intro p _; unfold gravity; positivity
    · refine ⟨(a, b), Finset.mem_offDiag.2 ⟨mem_univ _, mem_univ _, hab.ne⟩, ?_⟩
      unfold gravity
      have h1 : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).2 ⟨b, hab⟩
      have h2' : 0 < G.degree b := (G.degree_pos_iff_exists_adj b).2 ⟨a, hab.symm⟩
      have hd : 0 < G.dist a b := by rw [SimpleGraph.dist_eq_one_iff_adj.2 hab]; norm_num
      positivity
  have hmean : 0 < meanGravity G := by unfold meanGravity; positivity
  have hmean_le : meanGravity G ≤ (S ^ 2 - S ^ 2 / n) / (n - 1) / (n * (n - 1)) := by
    unfold meanGravity; exact div_le_div_of_nonneg_right hsumg hN.le
  -- main inequality: λ · mean ≤ size
  have hm0 : (0 : ℝ) < size G := by
    have : 0 < S := by
      rw [hS]; exact Finset.sum_pos' (fun v _ => by positivity) ⟨a, mem_univ _, by
        have := (G.degree_pos_iff_exists_adj a).2 ⟨b, hab⟩; exact_mod_cast this⟩
    linarith
  have hkey : eig G i * meanGravity G ≤ size G := by
    have hb : (S ^ 2 - S ^ 2 / n) / (n - 1) / (n * (n - 1)) = 4 * (size G : ℝ) ^ 2 / (n ^ 2 * (n - 1)) := by
      rw [hSm]; field_simp; ring
    have hlam0 : 0 ≤ eig G i := hi.le
    calc eig G i * meanGravity G ≤ eig G i * (4 * (size G : ℝ) ^ 2 / (n ^ 2 * (n - 1))) := by
          rw [← hb]; exact mul_le_mul_of_nonneg_left hmean_le hlam0
      _ ≤ size G := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have h4m : 4 * (size G : ℝ) ^ 2 ≤ n ^ 2 * (n - 1) := by
            have := hCS; rw [hSm] at this; nlinarith [hsq]
          have hm0' : (0 : ℝ) ≤ size G := hm0.le
          set T := 4 * (size G : ℝ) * eig G i with hT
          set R := n ^ 2 * (n - 1) with hR
          have hT0 : 0 ≤ T := by positivity
          have hR0 : 0 ≤ R := by positivity
          have hprod : 4 * (size G : ℝ) ^ 2 * eig G i ^ 2 ≤ R * (n - 1) :=
            mul_le_mul h4m hlam2 (sq_nonneg _) hR0
          have hTsq : T ^ 2 ≤ R ^ 2 := by
            have e1 : T ^ 2 = 4 * (4 * (size G : ℝ) ^ 2 * eig G i ^ 2) := by rw [hT]; ring
            have e2 : 4 * (R * (n - 1)) ≤ R ^ 2 := by
              have : 4 * (n - 1) ≤ n ^ 2 := by nlinarith [sq_nonneg (n - 2)]
              rw [hR]; nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ n ^ 2 * (n - 1) by positivity)]
            rw [e1]; linarith
          have hTR : T ≤ R := by
            by_contra h; push Not at h
            nlinarith [mul_lt_mul' h.le h hR0 (by linarith)]
          have : eig G i * (4 * (size G : ℝ) ^ 2) = (size G : ℝ) * T := by rw [hT]; ring
          rw [this]; exact mul_le_mul_of_nonneg_left hTR hm0'
  have : eig G i ≤ (size G : ℝ) / meanGravity G := by rw [le_div_iff₀ hmean]; exact hkey
  linarith


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoW291.wow291`. -/
def spec : Prop :=
  ∀ (h2 : 2 ≤ Fintype.card V)
    (hC3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hC4 : ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d)
    (i j : V) (hi : 0 < eig G i) (hj : 0 < eig G j),
    eig G i - eig G j ≤ (size G : ℝ) / meanGravity G

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec (V := V) G := by
  unfold spec
  intros
  apply wow291
  all_goals assumption

end WoW291
#print axioms WoW291.wow291

#print axioms WoW291.result
