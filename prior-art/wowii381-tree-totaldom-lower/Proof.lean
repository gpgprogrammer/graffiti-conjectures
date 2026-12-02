/-
  Graffiti.pc, Written on the Wall II, conjecture 381 (WoW II catalogue, uhd.edu):
    "If T is a tree on n > 2 vertices, then γT(T) ≥ number of isolates of <N(S(T))> / (Δ(S(T)) - 1),
     where S(T) is the set of support vertices."
  Δ(S(T)) = maximum degree (in T) of a support vertex.
-/
import Mathlib

open Finset

namespace WoWII381

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Support vertices: vertices adjacent to a leaf (degree-1 vertex). -/
def supports : Finset V := univ.filter (fun s => ∃ v, G.Adj s v ∧ G.degree v = 1)

/-- `N(S)`: the (open) neighbourhood of the support vertices. -/
def NS : Finset V := univ.filter (fun v => ∃ s ∈ supports G, G.Adj s v)

/-- Isolated vertices of the induced subgraph `<N(S)>`. -/
def isoNS : Finset V := (NS G).filter (fun v => ∀ u, G.Adj v u → u ∉ NS G)

/-- `Δ(S)`: maximum degree of a support vertex. -/
def DeltaS : ℕ := (supports G).sup (fun s => G.degree s)

/-- Total dominating set. -/
def IsTDS (D : Finset V) : Prop := ∀ v, ∃ u ∈ D, G.Adj v u

/-- Total domination number `γt` (minimum size of a total dominating set). -/
noncomputable def gammaT : ℕ := sInf {k | ∃ D : Finset V, IsTDS G D ∧ D.card = k}

omit [DecidableEq V] in
lemma eq_of_adj_of_degree_one {v a b : V} (hv : G.degree v = 1) (ha : G.Adj v a) (hb : G.Adj v b) :
    a = b := by
  have h := (G.card_neighborFinset_eq_degree v).trans hv
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h
  have ha' : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).2 ha
  have hb' : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).2 hb
  rw [hc] at ha' hb'; simp at ha' hb'; rw [ha', hb']

omit [DecidableEq V] in
lemma supports_subset {D : Finset V} (hD : IsTDS G D) : supports G ⊆ D := by
  intro s hs
  obtain ⟨v, hsv, hv⟩ := (mem_filter.1 hs).2
  obtain ⟨u, hu, hvu⟩ := hD v
  have : u = s := eq_of_adj_of_degree_one G hv hvu hsv.symm
  rwa [this] at hu

/-- Main counting inequality: `|isoNS| + (Δ(S) - 1)·0 ≤ (Δ(S) - 1)·|D|` for every TDS `D`, provided `Δ(S) ≥ 2`. -/
theorem iso_le (D : Finset V) (hD : IsTDS G D) (hΔ : 2 ≤ DeltaS G) :
    (isoNS G).card ≤ (DeltaS G - 1) * D.card := by
  classical
  set S := supports G
  let Siso := S.filter (fun s => ∀ u, G.Adj s u → u ∉ S)
  -- choose a dominator for every vertex
  have hdom : ∀ v, ∃ u, u ∈ D ∧ G.Adj v u := fun v => by obtain ⟨u, hu, h⟩ := hD v; exact ⟨u, hu, h⟩
  choose w hwD hwA using hdom
  let W := Siso.image w
  have hSD : S ⊆ D := supports_subset G hD
  -- W avoids S
  have hWS : Disjoint W S := by
    rw [Finset.disjoint_left]; intro x hx hxS
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 hs).2 (w s) (hwA s) hxS
  have hWD : W ⊆ D := by intro x hx; obtain ⟨s, -, rfl⟩ := mem_image.1 hx; exact hwD s
  have hWcard : W.card + S.card ≤ D.card := by
    rw [← card_union_of_disjoint hWS]; exact card_le_card (union_subset hWD hSD)
  -- covering of isoNS
  have hcover : isoNS G ⊆ W ∪ Siso.biUnion (fun s => (G.neighborFinset s).erase (w s)) := by
    intro v hv
    obtain ⟨hvN, hviso⟩ := mem_filter.1 hv
    obtain ⟨s, hsS, hsv⟩ := (mem_filter.1 hvN).2
    have hsIso : s ∈ Siso := by
      refine mem_filter.2 ⟨hsS, fun u hsu huS => ?_⟩
      -- then s ∈ NS (adjacent to support u), contradicting isolation of v
      have hsN : s ∈ NS G := mem_filter.2 ⟨mem_univ _, u, huS, hsu.symm⟩
      exact hviso s hsv.symm hsN
    by_cases hvw : v = w s
    · exact mem_union_left _ (mem_image.2 ⟨s, hsIso, hvw.symm⟩)
    · refine mem_union_right _ (mem_biUnion.2 ⟨s, hsIso, ?_⟩)
      exact mem_erase.2 ⟨hvw, (G.mem_neighborFinset s v).2 hsv⟩
  have hdegS : ∀ s ∈ S, G.degree s ≤ DeltaS G := fun s hs =>
    Finset.le_sup (f := fun s => G.degree s) hs
  have hsum : (Siso.biUnion (fun s => (G.neighborFinset s).erase (w s))).card ≤ (DeltaS G - 1) * S.card := by
    calc _ ≤ ∑ s ∈ Siso, ((G.neighborFinset s).erase (w s)).card := card_biUnion_le
      _ = ∑ s ∈ Siso, (G.degree s - 1) := by
          refine sum_congr rfl (fun s _ => ?_)
          rw [card_erase_of_mem ((G.mem_neighborFinset s (w s)).2 (hwA s)), G.card_neighborFinset_eq_degree]
      _ ≤ ∑ _s ∈ Siso, (DeltaS G - 1) := by
          refine sum_le_sum (fun s hs => ?_); have := hdegS s (mem_filter.1 hs).1; omega
      _ = (DeltaS G - 1) * Siso.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ (DeltaS G - 1) * S.card := Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
  have h1 := card_le_card hcover
  have h2 := card_union_le W (Siso.biUnion (fun s => (G.neighborFinset s).erase (w s)))
  -- |iso| ≤ |W| + (Δ-1)|S| ≤ (|D| - |S|) + (Δ-1)|S| ≤ (Δ-1)|D|
  have : W.card + (DeltaS G - 1) * S.card ≤ (DeltaS G - 1) * D.card := by
    have hDS : S.card ≤ D.card := card_le_card hSD
    nlinarith [hWcard, hDS, Nat.sub_add_cancel (show 1 ≤ DeltaS G by omega)]
  omega

/-- In a connected graph on ≥ 3 vertices, a support vertex has degree ≥ 2 (so `Δ(S) ≥ 2` if `S ≠ ∅`). -/
lemma two_le_degree_of_support (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {s : V} (hs : s ∈ supports G) :
    2 ≤ G.degree s := by
  classical
  obtain ⟨v, hsv, hv⟩ := (mem_filter.1 hs).2
  by_contra hlt; push Not at hlt
  have hs1 : G.degree s = 1 := by
    have : 0 < G.degree s := (G.degree_pos_iff_exists_adj s).2 ⟨v, hsv⟩
    omega
  -- a third vertex x ∉ {s, v}
  obtain ⟨x, hx⟩ : ∃ x, x ∉ ({s, v} : Finset V) := by
    by_contra h; push Not at h
    have : Fintype.card V ≤ ({s, v} : Finset V).card := by
      rw [← card_univ]; exact card_le_card (fun y _ => h y)
    have := card_le_two (a := s) (b := v); omega
  simp only [mem_insert, mem_singleton, not_or] at hx
  -- shortest walk from s to x
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist s x
  have hpath := p.isPath_of_length_eq_dist hp
  cases p with
  | nil => exact hx.1 rfl
  | cons h1 q =>
    rename_i a
    have ha : a = v := eq_of_adj_of_degree_one G hs1 h1 hsv
    subst ha
    cases q with
    | nil => exact hx.2 rfl
    | cons h2 r =>
      rename_i b
      have hb : b = s := eq_of_adj_of_degree_one G hv h2 hsv.symm
      subst hb
      have := hpath.support_nodup
      simp at this

/-- **WoW II 381.** For a tree `T` on `n ≥ 3` vertices: `isolates(<N(S)>) ≤ (Δ(S) - 1)·γt(T)`; equivalently
`γt(T) ≥ isolates(<N(S)>)/(Δ(S) - 1)` whenever `T` has a support vertex (then `Δ(S) ≥ 2`). -/
theorem wowii381 (hT : G.IsTree) (hn : 3 ≤ Fintype.card V) :
    (isoNS G).card ≤ (DeltaS G - 1) * gammaT G ∧
    ((supports G).Nonempty → ((isoNS G).card : ℚ) / ((DeltaS G : ℚ) - 1) ≤ gammaT G) := by
  classical
  have hG := hT.connected
  -- every vertex has a neighbour, so `univ` is a TDS and γt is attained
  have hnb : ∀ v : V, ∃ u, G.Adj v u := by
    intro v
    obtain ⟨x, hx⟩ : ∃ x, x ≠ v := by
      by_contra h; push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => (h a).trans (h b).symm)
      omega
    obtain ⟨p⟩ := hG.preconnected v x
    cases p with
    | nil => exact absurd rfl hx
    | cons h _ => exact ⟨_, h⟩
  have hne : {k | ∃ D : Finset V, IsTDS G D ∧ D.card = k}.Nonempty :=
    ⟨_, univ, fun v => by obtain ⟨u, hu⟩ := hnb v; exact ⟨u, mem_univ _, hu⟩, rfl⟩
  obtain ⟨D, hD, hDc⟩ := Nat.sInf_mem hne
  have hγ : gammaT G = D.card := hDc.symm
  by_cases hS : (supports G).Nonempty
  · obtain ⟨s, hs⟩ := hS
    have h2 : 2 ≤ DeltaS G :=
      (two_le_degree_of_support G hG hn hs).trans (Finset.le_sup (f := fun s => G.degree s) hs)
    have key := iso_le G D hD h2
    refine ⟨by rw [hγ]; exact key, fun _ => ?_⟩
    have hpos : (0 : ℚ) < (DeltaS G : ℚ) - 1 := by
      have : (2 : ℚ) ≤ DeltaS G := by exact_mod_cast h2
      linarith
    rw [div_le_iff₀ hpos, hγ]
    have : ((isoNS G).card : ℚ) ≤ ((DeltaS G - 1 : ℕ) : ℚ) * D.card := by exact_mod_cast key
    rw [Nat.cast_sub (by omega), Nat.cast_one] at this
    linarith
  · have hNS : NS G = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨s, hs, -⟩ := (mem_filter.1 hv).2
      exact hS ⟨s, hs⟩
    have : isoNS G = ∅ := by simp [isoNS, hNS]
    exact ⟨by simp [this], fun h => absurd h hS⟩


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII381.wowii381`. -/
def spec : Prop :=
  ∀ (hT : G.IsTree) (hn : 3 ≤ Fintype.card V),
    (isoNS G).card ≤ (DeltaS G - 1) * gammaT G ∧
    ((supports G).Nonempty → ((isoNS G).card : ℚ) / ((DeltaS G : ℚ) - 1) ≤ gammaT G)

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec (V := V) G := by
  unfold spec
  intros
  apply wowii381
  all_goals assumption

end WoWII381
#print axioms WoWII381.wowii381

#print axioms WoWII381.result
