import Mathlib

/-!
# Graffiti.pc (Written on the Wall II) Conjecture 446

Let `G` be a connected graph on `n > 3` vertices. Then `α₂(G) ≤ pN(A) + |V ∖ S|`, where `A` is the
set of minimum degree vertices and `S` is the set of support vertices.

`α₂` is the 2-independence number (largest `I` with `G[I]` of maximum degree at most one) and
`pN(X)` is the number of vertices having exactly one neighbour in `X`.
-/

open Finset

namespace WoWII446

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `I` is 2-independent: every vertex of `I` has at most one neighbour in `I`. -/
def IsTwoIndependent (I : Finset V) : Prop :=
  ∀ v ∈ I, (G.neighborFinset v ∩ I).card ≤ 1

/-- The 2-independence number `α₂(G)`. -/
noncomputable def alpha2 : ℕ := sSup {k | ∃ I : Finset V, IsTwoIndependent G I ∧ I.card = k}

/-- `pN(X)`: the number of vertices with exactly one neighbour in `X`. -/
def pN (X : Finset V) : ℕ := (univ.filter (fun v => (G.neighborFinset v ∩ X).card = 1)).card

/-- Pendants (degree-one vertices). -/
def pendants : Finset V := univ.filter (fun v => G.degree v = 1)

/-- Support vertices: vertices adjacent to a pendant. -/
def supports : Finset V := univ.filter (fun v => ∃ p ∈ pendants G, G.Adj v p)

/-- Vertices of minimum degree. -/
def minDegVerts : Finset V := univ.filter (fun v => G.degree v = G.minDegree)

omit [DecidableEq V] in
lemma nbr_unique {x a b : V} (hx : G.degree x = 1) (ha : G.Adj x a) (hb : G.Adj x b) : a = b := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_one] at hx
  obtain ⟨c, hc⟩ := hx
  have ha' : a ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).2 ha
  have hb' : b ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).2 hb
  rw [hc, mem_singleton] at ha' hb'; rw [ha', hb']

omit [DecidableEq V] in
lemma walk_closed {p q : V} (hp : G.degree p = 1) (hq : G.degree q = 1)
    (hpq : G.Adj p q) : ∀ {u w : V} (_ : G.Walk u w), (u = p ∨ u = q) → (w = p ∨ w = q) := by
  intro u w W
  induction W with
  | nil => exact id
  | cons h _ ih =>
    intro hu
    apply ih
    rcases hu with rfl | rfl
    · exact Or.inr (nbr_unique G hp h hpq)
    · exact Or.inl (nbr_unique G hq h hpq.symm)

lemma pendants_not_adj (hG : G.Connected) (h3 : 3 ≤ Fintype.card V) {p q : V}
    (hp : G.degree p = 1) (hq : G.degree q = 1) (hpq : G.Adj p q) : False := by
  have : ∃ w, w ≠ p ∧ w ≠ q := by
    by_contra hcon
    push Not at hcon
    have : (univ : Finset V) ⊆ {p, q} := fun w _ => by
      by_cases h : w = p
      · simp [h]
      · simp [hcon w h]
    have := card_le_card this
    have := card_insert_le p ({q} : Finset V)
    simp only [card_univ, card_singleton] at *
    omega
  obtain ⟨w, hwp, hwq⟩ := this
  obtain ⟨W⟩ := hG.preconnected p w
  rcases walk_closed G hp hq hpq W (Or.inl rfl) with h | h
  · exact hwp h
  · exact hwq h

/-- Every 2-independent set has at most `pN(A) + |V ∖ S|` vertices. -/
theorem card_le (hG : G.Connected) (h3 : 3 ≤ Fintype.card V) (I : Finset V)
    (hI : IsTwoIndependent G I) :
    I.card ≤ pN G (minDegVerts G) + (univ \ supports G).card := by
  classical
  set P := pendants G
  set S := supports G
  have memP : ∀ x, x ∈ P ↔ G.degree x = 1 := fun x => by simp [P, pendants]
  have memS : ∀ x, x ∈ S ↔ ∃ p ∈ P, G.Adj x p := fun x => by simp [S, supports, P]
  have SP : ∀ x, x ∈ S → x ∉ P := by
    intro x hxS hxP
    obtain ⟨p, hp, hxp⟩ := (memS x).1 hxS
    exact pendants_not_adj G hG h3 ((memP x).1 hxP) ((memP p).1 hp) hxp
  set S1 := S.filter (fun s => (G.neighborFinset s ∩ P).card = 1)
  set S2 := S.filter (fun s => 2 ≤ (G.neighborFinset s ∩ P).card)
  -- |S| = |S1| + |S2|
  have hS : S.card = S1.card + S2.card := by
    rw [← card_union_of_disjoint]
    · congr 1; ext s
      simp only [S1, S2, mem_union, mem_filter]
      constructor
      · intro hs
        obtain ⟨p, hp, hsp⟩ := (memS s).1 hs
        have : 0 < (G.neighborFinset s ∩ P).card := card_pos.mpr ⟨p, by simp [hp, hsp]⟩
        by_cases h1 : (G.neighborFinset s ∩ P).card = 1
        · exact Or.inl ⟨hs, h1⟩
        · exact Or.inr ⟨hs, by omega⟩
      · rintro (h | h) <;> exact h.1
    · rw [disjoint_left]; intro s h1 h2
      simp only [S1, S2, mem_filter] at h1 h2; omega
  -- pN(A) ≥ |S1|
  have hpN : S1.card ≤ pN G (minDegVerts G) := by
    rcases S1.eq_empty_or_nonempty with h | ⟨s0, hs0⟩
    · rw [h]; simp
    · -- there is a pendant, so the minimum degree vertices are exactly the pendants
      have hA : minDegVerts G = P := by
        simp only [S1, mem_filter] at hs0
        obtain ⟨p, hp, _⟩ := (memS s0).1 hs0.1
        have hpdeg := (memP p).1 hp
        have hmin1 : G.minDegree = 1 := by
          apply le_antisymm
          · rw [← hpdeg]; exact G.minDegree_le_degree p
          · have : Nonempty V := ⟨p⟩
            have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
            obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
            rw [hv]
            exact hG.preconnected.degree_pos_of_nontrivial v
        ext x; simp [minDegVerts, hmin1, memP]
      rw [hA]
      apply card_le_card
      intro s hs
      simp only [S1, mem_filter] at hs
      simp only [mem_filter, mem_univ, true_and]; exact hs.2
  -- every s ∈ I ∩ S2 has a pendant outside I
  have hex : ∀ s ∈ I ∩ S2, ∃ p, p ∈ G.neighborFinset s ∩ P ∧ p ∉ I := by
    intro s hs
    simp only [mem_inter, S2, mem_filter] at hs
    by_contra hno
    push Not at hno
    have hsub : G.neighborFinset s ∩ P ⊆ G.neighborFinset s ∩ I := by
      intro p hp; exact mem_inter.2 ⟨(mem_inter.1 hp).1, hno p hp⟩
    have := card_le_card hsub
    have := hI s hs.1
    omega
  choose! f hf using hex
  have hfP : ∀ s ∈ I ∩ S2, f s ∈ P := fun s hs => (mem_inter.1 (hf s hs).1).2
  have hfadj : ∀ s ∈ I ∩ S2, G.Adj s (f s) := fun s hs =>
    (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_inter.1 (hf s hs).1).1
  have hfinj : Set.InjOn f (I ∩ S2 : Finset V) := by
    intro s hs t ht hst
    have h1 := hfadj s hs; have h2 := hfadj t ht
    rw [hst] at h1
    exact nbr_unique G ((memP _).1 (hfP t ht)) h1.symm h2.symm
  set J := (I \ S2) ∪ (I ∩ S2).image f
  have hdisj : Disjoint (I \ S2) ((I ∩ S2).image f) := by
    rw [disjoint_left]; intro x hx hx'
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hx'
    exact (hf s hs).2 (mem_sdiff.1 hx).1
  have hJcard : J.card = I.card := by
    rw [card_union_of_disjoint hdisj, card_image_of_injOn hfinj]
    have := card_sdiff_add_card_inter I S2
    omega
  have hJS2 : J ⊆ univ \ S2 := by
    intro x hx
    simp only [mem_sdiff, mem_univ, true_and]
    rcases mem_union.1 hx with h | h
    · exact (mem_sdiff.1 h).2
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 h
      intro hS2
      exact SP _ (mem_filter.1 hS2).1 (hfP s hs)
  have hJ := card_le_card hJS2
  have hcompl : (univ \ S2).card + S2.card = (univ \ S).card + S.card := by
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_sdiff_add_card_eq_card (subset_univ _)]
  omega

/-- **WoW II 446.** -/
theorem wowii446 (hG : G.Connected) (h4 : 3 < Fintype.card V) :
    alpha2 G ≤ pN G (minDegVerts G) + (univ \ supports G).card := by
  apply csSup_le
  · exact ⟨0, ∅, fun v hv => by simp at hv, rfl⟩
  · rintro k ⟨I, hI, rfl⟩
    exact card_le G hG (by omega) I hI


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII446.wowii446`. -/
def spec : Prop :=
  ∀ (hG : G.Connected) (h4 : 3 < Fintype.card V),
    alpha2 G ≤ pN G (minDegVerts G) + (univ \ supports G).card

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec (V := V) G := by
  unfold spec
  intros
  apply wowii446
  all_goals assumption

end WoWII446
#print axioms WoWII446.wowii446

#print axioms WoWII446.result
