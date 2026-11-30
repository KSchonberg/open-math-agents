import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H2_R1
import Mathlib

/-!
For a balanced set of points, count pairs by the line through them. Each
line other than the distinguished line contains zero or one base point and
at most two off-line points. Mixed ordered pairs and distinct ordered
off-line pairs have the same total count. Their difference on individual
lines gives the asserted identity. Formalization by @KSchonberg with Codex.
-/

open Finset EuclideanGeometry
open scoped Classical

namespace OrdinaryLineCount

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def joinPair (z : V × V) : AffineSubspace ℝ V :=
  line[ℝ, z.1, z.2]

private noncomputable def secants (s : Finset V) : Finset (AffineSubspace ℝ V) :=
  s.offDiag.image joinPair

private noncomputable def hits (s : Finset V) (l : AffineSubspace ℝ V) : Finset V :=
  s.filter (· ∈ l)

private theorem join_iff {s : Finset V} {l : AffineSubspace ℝ V}
    (hl : l ∈ secants s) {x y : V} (hxy : x ≠ y) :
    joinPair (x,y) = l ↔ x ∈ l ∧ y ∈ l := by
  obtain ⟨⟨u,v⟩, _, rfl⟩ := mem_image.mp hl
  constructor
  · intro h
    rw [← h]
    exact ⟨left_mem_affineSpan_pair ℝ x y, right_mem_affineSpan_pair ℝ x y⟩
  · intro h
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne h.1 h.2 hxy

private theorem mixed_pair_count (s A T : Finset V)
    (hA : A ⊆ s) (hT : T ⊆ s) (sep : ∀ x ∈ A, ∀ y ∈ T, x ≠ y) :
    A.card * T.card = ∑ l ∈ secants s, (hits A l).card * (hits T l).card := by
  have maps : (↑(A ×ˢ T) : Set (V × V)).MapsTo joinPair (secants s) := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_image_of_mem _ (mem_offDiag.mpr ⟨hA hx,hT hy,sep _ hx _ hy⟩)
  calc
    _ = (A ×ˢ T).card := by rw [card_product]
    _ = ∑ l ∈ secants s, ((A ×ˢ T).filter (fun z => joinPair z = l)).card :=
      card_eq_sum_card_fiberwise maps
    _ = _ := by
      apply sum_congr rfl
      intro l hl
      rw [← card_product]
      apply congrArg Finset.card
      ext ⟨x,y⟩
      simp only [mem_filter, mem_product, hits]
      constructor
      · rintro ⟨⟨hx,hy⟩,heq⟩
        obtain ⟨hxl,hyl⟩ := (join_iff hl (sep x hx y hy)).mp heq
        exact ⟨⟨hx,hxl⟩,hy,hyl⟩
      · rintro ⟨⟨hx,hxl⟩,hy,hyl⟩
        exact ⟨⟨hx,hy⟩,(join_iff hl (sep x hx y hy)).mpr ⟨hxl,hyl⟩⟩

private theorem off_pair_count (s T : Finset V) (hT : T ⊆ s) :
    T.card * T.card - T.card =
      ∑ l ∈ secants s, ((hits T l).card * (hits T l).card - (hits T l).card) := by
  have maps : (↑T.offDiag : Set (V × V)).MapsTo joinPair (secants s) := by
    intro z hz
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hz
    exact mem_image_of_mem _ (mem_offDiag.mpr ⟨hT hx,hT hy,ne⟩)
  calc
    _ = T.offDiag.card := T.offDiag_card.symm
    _ = ∑ l ∈ secants s, (T.offDiag.filter (fun z => joinPair z = l)).card :=
      card_eq_sum_card_fiberwise maps
    _ = _ := by
      apply sum_congr rfl
      intro l hl
      rw [← Finset.offDiag_card]
      apply congrArg Finset.card
      ext ⟨x,y⟩
      simp only [mem_filter, mem_offDiag, hits]
      constructor
      · rintro ⟨⟨hx,hy,ne⟩,heq⟩
        obtain ⟨hxl,hyl⟩ := (join_iff hl ne).mp heq
        exact ⟨⟨hx,hxl⟩,⟨hy,hyl⟩,ne⟩
      · rintro ⟨⟨hx,hxl⟩,⟨hy,hyl⟩,ne⟩
        exact ⟨⟨hx,hy,ne⟩,(join_iff hl ne).mpr ⟨hxl,hyl⟩⟩

/-- The incidence identity for any finite set of points satisfying the given line hypotheses. -/
theorem count (s : Finset V) (a b : V) (hseven : 7 ≤ s.card)
    (hbalance : s.card = 2 * (s.filter (· ∈ line[ℝ,a,b])).card + 1)
    (hfree : ∀ p q : V, p ∈ s → p ∉ line[ℝ,a,b] → q ∈ s →
      q ∉ line[ℝ,a,b] → p ≠ q →
        (s.filter (fun x => x ∉ line[ℝ,a,b] ∧ x ∈ line[ℝ,p,q])).card ≤ 2) :
    3 * ((ordinaryLines s).filter
      (fun l => ∃ p ∈ s, p ∈ line[ℝ,a,b] ∧ p ∈ l)).card = 2 * (ordinaryLines s).card := by
  classical
  let L := line[ℝ,a,b]
  let A := hits s L
  let T := s.filter (· ∉ L)
  let M := (ordinaryLines s).filter (fun l => ∃ p ∈ s, p ∈ L ∧ p ∈ l)
  change 3 * M.card = 2 * (ordinaryLines s).card
  change s.card = 2 * A.card + 1 at hbalance
  have hA : A ⊆ s := filter_subset _ _
  have hT : T ⊆ s := filter_subset _ _
  have sep : ∀ x ∈ A, ∀ y ∈ T, x ≠ y := by
    rintro x hx y hy rfl
    exact (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have hsplit := card_filter_add_card_filter_not (s := s) (· ∈ L)
  change A.card + T.card = s.card at hsplit
  have hthree : 3 ≤ A.card := by omega
  have balance : T.card = A.card + 1 := by omega
  have sameCounts : A.card * T.card = T.card * T.card - T.card := by
    rw [balance, Nat.add_mul, Nat.one_mul]
    omega
  have ordSub : ordinaryLines s ⊆ secants s := by
    intro l h
    obtain ⟨⟨x,hx,y,hy,ne,e⟩,_⟩ := mem_ordinaryLines.mp h
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,e⟩
  have mixSub : M ⊆ secants s := (filter_subset _ _).trans ordSub
  have perLine (l : AffineSubspace ℝ V) (hl : l ∈ secants s) :
      (hits A l).card * (hits T l).card + 2 * (if l ∈ ordinaryLines s then 1 else 0) =
      ((hits T l).card * (hits T l).card - (hits T l).card) + 3 * (if l ∈ M then 1 else 0) := by
    have shA : (hits s l).filter (· ∈ L) = hits A l := by
      ext p
      simp [hits, A, and_assoc, and_comm]
    have shT : (hits s l).filter (· ∉ L) = hits T l := by
      ext p
      simp [hits, T, and_assoc, and_comm]
    have partition : (hits A l).card + (hits T l).card = (hits s l).card := by
      rw [← shA, ← shT, card_filter_add_card_filter_not]
    obtain ⟨⟨u,v⟩,huv,he⟩ := mem_image.mp hl
    obtain ⟨hu,hv,ne⟩ := mem_offDiag.mp huv
    obtain ⟨hul,hvl⟩ := (join_iff hl ne).mp he
    have htwo : 1 < (hits s l).card := one_lt_card.mpr
      ⟨u, mem_filter.mpr ⟨hu,hul⟩, v, mem_filter.mpr ⟨hv,hvl⟩, ne⟩
    have ord : l ∈ ordinaryLines s ↔ (hits A l).card + (hits T l).card = 2 := by
      rw [partition]
      exact ⟨fun h => (mem_ordinaryLines.mp h).2,
        fun h => mem_ordinaryLines.mpr ⟨⟨u,hu,v,hv,ne,he⟩,h⟩⟩
    have mix : l ∈ M ↔ l ∈ ordinaryLines s ∧ 0 < (hits A l).card := by
      simp [M, A, hits, card_pos, Finset.Nonempty, and_assoc]
    by_cases base : l = L
    · rw [base] at ord mix ⊢
      have z : hits T L = ∅ := by
        ext p
        simp [hits, T]
      have allA : hits A L = A := by
        ext p
        simp [A, hits]
      have noOrd : L ∉ ordinaryLines s := by
        intro h
        have h2 := ord.mp h
        simp [allA,z] at h2
        omega
      have noMix : L ∉ M := fun h => noOrd (mix.mp h).1
      simp [z,noOrd,noMix]
    · have atMostOne : (hits A l).card ≤ 1 := by
        apply card_le_one.mpr
        intro p hp q hq
        by_contra ne'
        obtain ⟨hpA,hpl⟩ := mem_filter.mp hp
        obtain ⟨hqA,hql⟩ := mem_filter.mp hq
        have e : joinPair (p,q) = l := (join_iff hl ne').mpr ⟨hpl,hql⟩
        have e' : joinPair (p,q) = L :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_filter.mp hpA).2 (mem_filter.mp hqA).2 ne'
        exact base (e.symm.trans e')
      have atMostTwo : (hits T l).card ≤ 2 := by
        by_contra! large
        obtain ⟨p,hp,q,hq,ne'⟩ := one_lt_card.mp (by omega : 1 < (hits T l).card)
        obtain ⟨hpT,hpl⟩ := mem_filter.mp hp
        obtain ⟨hqT,hql⟩ := mem_filter.mp hq
        have e : line[ℝ,p,q] = l := (join_iff hl ne').mpr ⟨hpl,hql⟩
        have bound := hfree p q (hT hpT) (mem_filter.mp hpT).2
          (hT hqT) (mem_filter.mp hqT).2 ne'
        rw [e] at bound
        have eq' : hits T l = s.filter (fun x => x ∉ L ∧ x ∈ l) := by
          ext x
          simp [hits, T, and_assoc]
        rw [eq'] at large
        exact (Nat.not_lt_of_ge bound) large
      have cases : ((hits A l).card = 0 ∧ (hits T l).card = 2) ∨
          ((hits A l).card = 1 ∧ (hits T l).card = 1) ∨
          ((hits A l).card = 1 ∧ (hits T l).card = 2) := by omega
      rcases cases with ⟨ha,ht⟩ | ⟨ha,ht⟩ | ⟨ha,ht⟩ <;> simp [mix,ord,ha,ht]
  have total := sum_congr (s₁ := secants s) rfl perLine
  simp only [sum_add_distrib, ← mul_sum] at total
  rw [← mixed_pair_count s A T hA hT sep, ← off_pair_count s T hT,
    ← card_eq_sum_ite ordSub, ← card_eq_sum_ite mixSub, sameCounts] at total
  omega

end OrdinaryLineCount

theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H2_R1.H1 := by
  intro s a b hseven _ hbalance hfree
  exact OrdinaryLineCount.count s a b hseven hbalance hfree
