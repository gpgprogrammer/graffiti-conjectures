import Mathlib

/-!
# Graffiti.pc (Written on the Wall II) Conjecture 397c

If `G` is a connected graph on `n > 2` vertices, then `γ₂(G) ≤ |V − N(P)| + γ(G²)`,
where `P` is the set of pendants and `G²` is the square of `G`.
-/

open Finset

namespace WoWII397c

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `D` is 2-dominating: every vertex outside `D` has at least two neighbours in `D`. -/
def IsTwoDominating (D : Finset V) : Prop :=
  ∀ v, v ∉ D → 2 ≤ (G.neighborFinset v ∩ D).card

/-- The 2-domination number `γ₂(G)`. -/
noncomputable def gamma2 : ℕ := sInf {k | ∃ D : Finset V, IsTwoDominating G D ∧ D.card = k}

/-- `F` dominates the square `G²`: every vertex is within distance two of `F`. -/
def IsSqDominating (F : Finset V) : Prop :=
  ∀ v, ∃ x ∈ F, v = x ∨ G.Adj v x ∨ ∃ w, G.Adj v w ∧ G.Adj w x

/-- The domination number `γ(G²)` of the square of `G`. -/
noncomputable def gammaSq : ℕ := sInf {k | ∃ F : Finset V, IsSqDominating G F ∧ F.card = k}

/-- Open neighbourhood `N(X)` of a vertex set. -/
def nbhd (X : Finset V) : Finset V := univ.filter (fun v => ∃ u ∈ X, G.Adj v u)

/-- The set of pendants (degree-one vertices). -/
def pendants : Finset V := univ.filter (fun v => G.degree v = 1)

lemma gamma2_le (D : Finset V) (hD : IsTwoDominating G D) : gamma2 G ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma exists_sqdom : ∃ F : Finset V, IsSqDominating G F ∧ F.card = gammaSq G :=
  Nat.sInf_mem (s := {k | ∃ F : Finset V, IsSqDominating G F ∧ F.card = k})
    ⟨_, univ, fun v => ⟨v, mem_univ v, Or.inl rfl⟩, rfl⟩

omit [DecidableEq V] in
/-- A degree-one vertex has a unique neighbour. -/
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
    rename_i a b c
    intro hu
    apply ih
    rcases hu with rfl | rfl
    · exact Or.inr (nbr_unique G hp h hpq)
    · exact Or.inl (nbr_unique G hq h hpq.symm)

/-- In a connected graph on at least three vertices no two pendants are adjacent. -/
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

/-- **WoW II 397c.** -/
theorem wowii397c (hG : G.Connected) (h3 : 3 ≤ Fintype.card V) :
    gamma2 G ≤ (univ \ nbhd G (pendants G)).card + gammaSq G := by
  classical
  obtain ⟨F, hF, hFc⟩ := exists_sqdom G
  -- `f x` is the unique neighbour of a pendant `x`, and `x` otherwise
  let f : V → V := fun x =>
    if h : (G.neighborFinset x).card = 1 then (card_eq_one.mp h).choose else x
  have hf_pend : ∀ x y, G.degree x = 1 → G.Adj x y → f x = y := by
    intro x y hx hxy
    have h1 : (G.neighborFinset x).card = 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
    simp only [f, h1, dite_true]
    have hspec := (card_eq_one.mp h1).choose_spec
    have : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset _ _ _).2 hxy
    rw [hspec, mem_singleton] at this
    exact this.symm
  have hf_non : ∀ x, G.degree x ≠ 1 → f x = x := by
    intro x hx
    have h1 : ¬ (G.neighborFinset x).card = 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
    simp only [f, h1, dite_false]
  set P := pendants G
  set S := nbhd G P
  let D := (univ \ S) ∪ F.image f
  have memP : ∀ x, x ∈ P ↔ G.degree x = 1 := fun x => by simp [P, pendants]
  have memS : ∀ x, x ∈ S ↔ ∃ u ∈ P, G.Adj x u := fun x => by simp [S, nbhd]
  -- a vertex of `S` is not a pendant
  have S_not_P : ∀ x, x ∈ S → G.degree x ≠ 1 := by
    intro x hx hdeg
    obtain ⟨u, hu, hxu⟩ := (memS x).1 hx
    exact pendants_not_adj G hG h3 hdeg ((memP u).1 hu) hxu
  have hD : IsTwoDominating G D := by
    intro v hv
    simp only [D, mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not, mem_image] at hv
    obtain ⟨hvS, hvF⟩ := hv
    obtain ⟨p, hpP, hvp⟩ := (memS v).1 hvS
    have hpdeg : G.degree p = 1 := (memP p).1 hpP
    have hpD : p ∈ D := by
      simp only [D, mem_union, mem_sdiff, mem_univ, true_and]
      left; intro hpS; exact S_not_P p hpS hpdeg
    -- it suffices to find a second neighbour of `v` in `D`
    suffices h : ∃ u, u ≠ p ∧ G.Adj v u ∧ u ∈ D by
      obtain ⟨u, hup, hvu, huD⟩ := h
      have h2 : ({p, u} : Finset V) ⊆ G.neighborFinset v ∩ D := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp [hvp, hpD]
        · simp [hvu, huD]
      have := card_le_card h2
      rw [card_pair (Ne.symm hup)] at this
      exact this
    by_contra hno
    push Not at hno
    -- every neighbour of `v` other than `p` lies in `S`
    have hnbrS : ∀ u, G.Adj v u → u ≠ p → u ∈ S := by
      intro u hvu hup
      by_contra huS
      have : u ∈ D := by simp [D, huS]
      exact hno u hup hvu this
    obtain ⟨x, hxF, hx⟩ := hF p
    rcases hx with hpx | hpx | ⟨w, hpw, hwx⟩
    · exact hvF ⟨x, hxF, hpx ▸ hf_pend p v hpdeg hvp.symm⟩
    · have hxv : x = v := nbr_unique G hpdeg hpx hvp.symm
      exact hvF ⟨x, hxF, by rw [hxv]; exact hf_non v (S_not_P v hvS)⟩
    · have hwv : w = v := nbr_unique G hpdeg hpw hvp.symm
      rw [hwv] at hwx
      by_cases hxp : x = p
      · exact hvF ⟨x, hxF, hxp ▸ hf_pend p v hpdeg hvp.symm⟩
      · have hxS := hnbrS x hwx hxp
        have hxD : x ∈ D := by
          simp only [D, mem_union, mem_image]
          exact Or.inr ⟨x, hxF, hf_non x (S_not_P x hxS)⟩
        exact hno x hxp hwx hxD
  calc gamma2 G ≤ D.card := gamma2_le G D hD
    _ ≤ (univ \ S).card + (F.image f).card := card_union_le _ _
    _ ≤ (univ \ S).card + F.card := by have := card_image_le (s := F) (f := f); omega
    _ = (univ \ S).card + gammaSq G := by rw [hFc]


set_option linter.unusedVariables false in
/-- The statement proved in Proof.lean as `WoWII397c.wowii397c`. -/
def spec : Prop :=
  ∀ (hG : G.Connected) (h3 : 3 ≤ Fintype.card V),
    gamma2 G ≤ (univ \ nbhd G (pendants G)).card + gammaSq G

/-- `Spec.lean`'s statement, proved. -/
theorem result : spec (V := V) G := by
  unfold spec
  intros
  apply wowii397c
  all_goals assumption

end WoWII397c
#print axioms WoWII397c.wowii397c

#print axioms WoWII397c.result
