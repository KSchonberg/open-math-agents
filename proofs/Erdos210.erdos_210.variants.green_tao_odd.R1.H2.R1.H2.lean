import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H2_R1
import Mathlib

/-!
Projecting an off-line point onto the pencil of lines through a moving base point gives an
affine function of the base coordinate. At each base point, inspect the highest and lowest
values. A lone extremum gives an ordinary line. At a tied extremum, select the function
that moves farther outward as the coordinate increases. Such a function can be selected
only once. Counting these selections and using the parity of the fibers gives the bound.
-/

open Finset EuclideanGeometry
open scoped Classical

namespace ExtremalOrdinaryLines

noncomputable section

variable {ι : Type*}

private def value (m b : ι → ℝ) (t : ℝ) (i : ι) := m i * t + b i

private def oriented (upper : Bool) (z : ℝ) := if upper then -z else z

private def Best (m b : ι → ℝ) (t : ℝ) (upper : Bool) (i : ι) : Prop :=
  ∀ j, oriented upper (value m b t i) ≤ oriented upper (value m b t j)

/-- A tied extremum, marked by the affine function moving outward to its right. -/
private structure Mark (m b : ι → ℝ) (t : ℝ) (upper : Bool) (i : ι) : Prop where
  best : Best m b t upper i
  tie : ∃ j, value m b t i = value m b t j ∧ oriented upper (m i) < oriented upper (m j)

/-- A marked function cannot be marked at a later parameter, on either side. -/
private lemma marks_cannot_follow {m b : ι → ℝ} {s t : ℝ} {u v : Bool} {i : ι}
    (hst : s < t) (h : Mark m b s u i) (k : Mark m b t v i) : False := by
  obtain ⟨j, hj, hm⟩ := h.tie
  obtain ⟨l, hl, hn⟩ := k.tie
  have h₁ := h.best l
  have h₂ := k.best j
  cases u <;> cases v <;>
    simp [oriented, value] at hm hn hj hl h₁ h₂
  · nlinarith [mul_pos (sub_pos.mpr hst) (sub_pos.mpr hn)]
  · nlinarith [mul_pos (sub_pos.mpr hst) (sub_pos.mpr hm)]
  · nlinarith [mul_pos (sub_pos.mpr hst) (sub_pos.mpr hm)]
  · nlinarith [mul_pos (sub_pos.mpr hst) (sub_pos.mpr hn)]

private lemma best_side_unique {m b : ι → ℝ} {t : ℝ} {u v : Bool} {i : ι}
    (spread : ∃ j k, value m b t j ≠ value m b t k)
    (h : Best m b t u i) (k : Best m b t v i) : u = v := by
  obtain ⟨j, l, he⟩ := spread
  by_contra huv
  apply he
  have hj := h j
  have hl := h l
  have kj := k j
  have kl := k l
  cases u <;> cases v <;> simp [oriented] at hj hl kj kl huv <;> linarith

private lemma mark_unique {m b : ι → ℝ} {s t : ℝ} {u v : Bool} {i : ι}
    (spread : ∃ j k, value m b s j ≠ value m b s k)
    (h : Mark m b s u i) (k : Mark m b t v i) : s = t ∧ u = v := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact (marks_cannot_follow hst h k).elim
  · exact ⟨rfl, best_side_unique spread h.best k.best⟩
  · exact (marks_cannot_follow hts k h).elim

private def Lonely (m b : ι → ℝ) (t : ℝ) (i : ι) : Prop :=
  ∀ j, value m b t j = value m b t i → j = i

private lemma choose_slot [Fintype ι] [Nonempty ι] (m b : ι → ℝ)
    (hinj : Function.Injective fun i => (m i, b i)) (t : ℝ) (u : Bool) :
    ∃ i, Mark m b t u i ∨ (Best m b t u i ∧ Lonely m b t i) := by
  classical
  obtain ⟨q, _, hq⟩ := univ.exists_min_image (fun i => oriented u (value m b t i))
    (univ_nonempty : (univ : Finset ι).Nonempty)
  let E := univ.filter fun j => value m b t j = value m b t q
  have memE (j : ι) : j ∈ E ↔ value m b t j = value m b t q := by simp [E]
  obtain ⟨i, hi, hm⟩ := E.exists_min_image (fun j => oriented u (m j)) ⟨q, (memE q).2 rfl⟩
  have eqi := (memE i).1 hi
  have bi : Best m b t u i := fun j => eqi ▸ hq j (mem_univ j)
  refine ⟨i, ?_⟩
  by_cases lone : Lonely m b t i
  · exact Or.inr ⟨bi, lone⟩
  · simp only [Lonely, not_forall] at lone
    obtain ⟨j, hj⟩ := lone
    push Not at hj
    obtain ⟨hv, hji⟩ := hj
    have hmne : m i ≠ m j := by
      intro h
      apply hji
      apply hinj
      exact Prod.ext h.symm (by dsimp [value] at hv; rw [h] at hv; linarith)
    have hne : oriented u (m i) ≠ oriented u (m j) := by
      cases u <;> simpa [oriented] using hmne
    exact Or.inl ⟨bi, j, hv.symm, lt_of_le_of_ne (hm j ((memE j).2 (hv.trans eqi))) hne⟩

private abbrev Isolated {A : Type*} (param : A → ℝ) (m b : ι → ℝ) :=
  {p : A × ι // Lonely m b (param p.1) p.2}

/-- Each of the two extrema per base point uses a distinct mark or a distinct singleton fiber. -/
private lemma count_extremes {A : Type*} [Fintype A] [Fintype ι] [Nonempty ι]
    (param : A → ℝ) (hp : Function.Injective param) (m b : ι → ℝ)
    (hinj : Function.Injective fun i => (m i, b i))
    (spread : ∀ a, ∃ j k, value m b (param a) j ≠ value m b (param a) k) :
    2 * Fintype.card A ≤ Fintype.card ι + Fintype.card (Isolated param m b) := by
  classical
  let rel (z : A × Bool) : ι ⊕ Isolated param m b → Prop
    | .inl i => Mark m b (param z.1) z.2 i
    | .inr p => p.val.1 = z.1 ∧ Best m b (param z.1) z.2 p.val.2
  have obtainLabel (z : A × Bool) : ∃ y, rel z y := by
    obtain ⟨i, hi | ⟨hbest, hlone⟩⟩ := choose_slot m b hinj (param z.1) z.2
    · exact ⟨.inl i, hi⟩
    · exact ⟨.inr ⟨(z.1, i), hlone⟩, rfl, hbest⟩
  choose label hlabel using obtainLabel
  have uniqueLabel (z w : A × Bool) (y : ι ⊕ Isolated param m b)
      (hz : rel z y) (hw : rel w y) : z = w := by
    cases y with
    | inl i =>
      obtain ⟨ha, hu⟩ := mark_unique (spread z.1) hz hw
      exact Prod.ext (hp ha) hu
    | inr v =>
      change v.val.1 = z.1 ∧ Best m b (param z.1) z.2 v.val.2 at hz
      change v.val.1 = w.1 ∧ Best m b (param w.1) w.2 v.val.2 at hw
      have hbase := hz.1.symm.trans hw.1
      exact Prod.ext hbase (best_side_unique (spread z.1) hz.2 (hbase ▸ hw.2))
  have inj : Function.Injective label :=
    fun z w h => uniqueLabel z w (label w) (h ▸ hlabel z) (hlabel w)
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective label inj

/-- Fibers of size at most two cannot all be pairs when the source has odd cardinality. -/
private lemma lonely_of_odd [Fintype ι] (m b : ι → ℝ) (t : ℝ)
    (hodd : Odd (Fintype.card ι))
    (small : ∀ i, (univ.filter fun j => value m b t j = value m b t i).card ≤ 2) :
    ∃ i, Lonely m b t i := by
  classical
  by_contra! hn
  let v := value m b t
  let ys := univ.image v
  have memY (i : ι) : v i ∈ ys := mem_image_of_mem v (mem_univ i)
  have two (z : ℝ) (hz : z ∈ ys) : (univ.filter fun j => v j = z).card = 2 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    have h := hn i
    simp only [Lonely, not_forall] at h
    obtain ⟨j, hj⟩ := h
    push Not at hj
    have hj' : j ∈ univ.filter (fun l => v l = v i) := mem_filter.mpr ⟨mem_univ _, hj.1⟩
    have hi' : i ∈ univ.filter (fun l => v l = v i) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hlo := one_lt_card.mpr ⟨j, hj', i, hi', hj.2⟩
    have hhi : (univ.filter fun j => v j = v i).card ≤ 2 := small i
    omega
  have hsum : Fintype.card ι = ∑ z ∈ ys, (univ.filter fun j => v j = z).card := by
    simpa only [card_univ] using
      (card_eq_sum_card_fiberwise (fun i (_ : i ∈ (univ : Finset ι)) => memY i))
  rw [sum_congr rfl two, sum_const, nsmul_eq_mul] at hsum
  obtain ⟨k, hk⟩ := hodd
  omega

private lemma bound_from_fibers {A : Type*} [Fintype A] [Fintype ι] [Nonempty ι]
    (param : A → ℝ) (hp : Function.Injective param) (m b : ι → ℝ)
    (hinj : Function.Injective fun i => (m i, b i))
    (spread : ∀ a, ∃ j k, value m b (param a) j ≠ value m b (param a) k)
    (small : ∀ a i, (univ.filter fun j => value m b (param a) j = value m b (param a) i).card ≤ 2)
    (hsize : Fintype.card ι = Fintype.card A + 1) :
    2 * ((2 * Fintype.card A + 1) / 4) ≤ Fintype.card (Isolated param m b) := by
  classical
  have h := count_extremes param hp m b hinj spread
  by_cases he : Fintype.card A % 2 = 0
  · have hodd : Odd (Fintype.card ι) := ⟨Fintype.card A / 2, by omega⟩
    choose pick hpick using fun a => lonely_of_odd m b (param a) hodd (small a)
    let pair (a : A) : Isolated param m b := ⟨(a, pick a), hpick a⟩
    have hle := Fintype.card_le_of_injective pair
      (fun _ _ eq => congrArg (fun p : Isolated param m b => p.val.1) eq)
    omega
  · omega

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Coordinates along the base line and transverse to it, with a common nonzero scale. -/
private def along (a b x : Plane) : ℝ :=
  (b 0 - a 0) * (x 0 - a 0) + (b 1 - a 1) * (x 1 - a 1)

private def across (a b x : Plane) : ℝ :=
  (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0)

private def scale (a b : Plane) : ℝ := (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2

private lemma scale_ne {a b : Plane} (hab : a ≠ b) : scale a b ≠ 0 := by
  have sep : b 0 ≠ a 0 ∨ b 1 ≠ a 1 := by
    by_contra! h
    apply hab
    ext i
    fin_cases i <;> simp_all
  dsimp [scale]
  rcases sep with h | h
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg (b 1 - a 1)]
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg (b 0 - a 0)]

private lemma coords_injective {a b x y : Plane} (hab : a ≠ b)
    (hu : along a b x = along a b y) (hv : across a b x = across a b y) : x = y := by
  dsimp [along, across] at hu hv
  have ex : scale a b * (x 0 - y 0) = 0 := by
    dsimp [scale]
    linear_combination (b 0 - a 0) * hu - (b 1 - a 1) * hv
  have ey : scale a b * (x 1 - y 1) = 0 := by
    dsimp [scale]
    linear_combination (b 1 - a 1) * hu + (b 0 - a 0) * hv
  have h₀ := sub_eq_zero.mp ((mul_eq_zero.mp ex).resolve_left (scale_ne hab))
  have h₁ := sub_eq_zero.mp ((mul_eq_zero.mp ey).resolve_left (scale_ne hab))
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

private lemma along_line (a b p q : Plane) (r : ℝ) :
    along a b (AffineMap.lineMap p q r) = along a b p + r * (along a b q - along a b p) := by
  simp [along, AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  ring

private lemma across_line (a b p q : Plane) (r : ℝ) :
    across a b (AffineMap.lineMap p q r) = across a b p + r * (across a b q - across a b p) := by
  simp [across, AffineMap.lineMap_apply_module', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  ring

private lemma base_line_iff {a b x : Plane} (hab : a ≠ b) :
    x ∈ line[ℝ,a,b] ↔ across a b x = 0 := by
  have ua : along a b a = 0 := by simp [along]
  have ub : along a b b = scale a b := by dsimp [along, scale]; ring
  have va : across a b a = 0 := by simp [across]
  have vb : across a b b = 0 := by dsimp [across]; ring
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r,rfl⟩
    simp [across_line, va, vb]
  · intro hx
    refine ⟨along a b x / scale a b, coords_injective hab ?_ ?_⟩
    · simp [along_line, ua, ub, scale_ne hab]
    · simp [across_line, va, vb, hx]

private lemma join_coords {a b p q y : Plane} (hab : a ≠ b)
    (hp : across a b p = 0) (hq : across a b q ≠ 0) :
    y ∈ line[ℝ,p,q] ↔ (along a b y - along a b p) * across a b q =
      (along a b q - along a b p) * across a b y := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r,rfl⟩
    rw [along_line, across_line, hp]
    ring
  · intro he
    refine ⟨across a b y / across a b q, coords_injective hab ?_ ?_⟩
    · rw [along_line]
      field_simp [hq]
      nlinarith only [he]
    · simp [across_line, hp, hq]

private def pencilSlope (a b x : Plane) := -(across a b x)⁻¹

private def pencilIntercept (a b x : Plane) := along a b x / across a b x

private lemma pencil_injective {a b x y : Plane} (hab : a ≠ b) (hy : across a b y ≠ 0)
    (hm : pencilSlope a b x = pencilSlope a b y)
    (hc : pencilIntercept a b x = pencilIntercept a b y) : x = y := by
  have hv : across a b x = across a b y := by simpa [pencilSlope] using hm
  apply coords_injective hab _ hv
  change along a b x / across a b x = along a b y / across a b y at hc
  rw [hv] at hc
  exact (div_left_inj' hy).mp hc

/-- Two off-line points have the same pencil value exactly when they share a line through `p`. -/
private lemma join_value {a b p q y : Plane} (hab : a ≠ b) (hp : across a b p = 0)
    (hq : across a b q ≠ 0) (hy : across a b y ≠ 0) :
    y ∈ line[ℝ,p,q] ↔
      value (pencilSlope a b) (pencilIntercept a b) (along a b p) y =
      value (pencilSlope a b) (pencilIntercept a b) (along a b p) q := by
  have column (x : Plane) : value (pencilSlope a b) (pencilIntercept a b) (along a b p) x =
      (along a b x - along a b p) / across a b x := by
    dsimp [value, pencilSlope, pencilIntercept]
    ring
  rw [join_coords hab hp hq, column, column, div_eq_div_iff hy hq]

private lemma unique_base {a b p q x : Plane} (hp : p ∈ line[ℝ,a,b])
    (hq : q ∉ line[ℝ,a,b]) (hx : x ∈ line[ℝ,a,b]) (hl : x ∈ line[ℝ,p,q]) : x = p := by
  by_contra hne
  have e : line[ℝ,p,x] = line[ℝ,a,b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp hx (Ne.symm hne)
  have f : line[ℝ,p,x] = line[ℝ,p,q] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p q) hl (Ne.symm hne)
  exact hq (e ▸ f.symm ▸ right_mem_affineSpan_pair ℝ p q)

private theorem mixed_bound (s : Finset Plane) (a b : Plane) (seven : 7 ≤ s.card)
    (balanced : s.card = 2 * (s.filter (· ∈ line[ℝ,a,b])).card + 1)
    (free : ∀ p q : Plane, p ∈ s → p ∉ line[ℝ,a,b] → q ∈ s → q ∉ line[ℝ,a,b] → p ≠ q →
      (s.filter (fun x => x ∉ line[ℝ,a,b] ∧ x ∈ line[ℝ,p,q])).card ≤ 2) :
    2 * (s.card / 4) ≤ ((ordinaryLines s).filter
      (fun l => ∃ x ∈ s, x ∈ line[ℝ,a,b] ∧ x ∈ l)).card := by
  classical
  let L := line[ℝ,a,b]
  let A := s.filter (· ∈ L)
  let T := s.filter (· ∉ L)
  let O := (ordinaryLines s).filter (fun l => ∃ x ∈ s, x ∈ L ∧ x ∈ l)
  change 2 * (s.card / 4) ≤ O.card
  change s.card = 2 * A.card + 1 at balanced
  have split := card_filter_add_card_filter_not (s := s) (· ∈ L)
  change A.card + T.card = s.card at split
  have hab : a ≠ b := by
    rintro rfl
    have sub : A ⊆ {a} := by
      intro x hx
      have h := (mem_filter.mp hx).2
      simpa [L] using h
    have hc := card_le_card sub
    simp only [card_singleton] at hc
    omega
  have ha (p : ↥A) : p.val ∈ s ∧ p.val ∈ L := mem_filter.mp p.property
  have ht (q : ↥T) : q.val ∈ s ∧ q.val ∉ L := mem_filter.mp q.property
  have az (p : ↥A) : across a b p.val = 0 := (base_line_iff hab).mp (ha p).2
  have tn (q : ↥T) : across a b q.val ≠ 0 := fun e => (ht q).2 ((base_line_iff hab).mpr e)
  have : Nonempty ↥T := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨⟨x,hx⟩⟩
  let param (p : ↥A) := along a b p.val
  let m (q : ↥T) := pencilSlope a b q.val
  let c (q : ↥T) := pencilIntercept a b q.val
  have p_inj : Function.Injective param := fun p r h =>
    Subtype.ext (coords_injective hab h ((az p).trans (az r).symm))
  have q_inj : Function.Injective fun q : ↥T => (m q, c q) := by
    intro q r h
    exact Subtype.ext (pencil_injective hab (tn r) (congrArg Prod.fst h) (congrArg Prod.snd h))
  have joins (p : ↥A) (i j : ↥T) :
      j.val ∈ line[ℝ,p.val,i.val] ↔ value m c (param p) j = value m c (param p) i :=
    join_value hab (az p) (tn i) (tn j)
  -- The hypothesis on off-line secants bounds every fiber of the pencil.
  have small (p : ↥A) (i : ↥T) :
      (univ.filter fun j => value m c (param p) j = value m c (param p) i).card ≤ 2 := by
    let F := univ.filter fun j => value m c (param p) j = value m c (param p) i
    change F.card ≤ 2
    by_contra! large
    have on (q : ↥T) (hq : q ∈ F) : q.val ∈ line[ℝ,p.val,i.val] :=
      (joins p i q).mpr (mem_filter.mp hq).2
    obtain ⟨q,hq,r,hr,hne⟩ := one_lt_card.mp (show 1 < F.card by omega)
    have neq : q.val ≠ r.val := fun e => hne (Subtype.ext e)
    have eqL : line[ℝ,q.val,r.val] = line[ℝ,p.val,i.val] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (on q hq) (on r hr) neq
    have bound := free q.val r.val (ht q).1 (ht q).2 (ht r).1 (ht r).2 neq
    rw [eqL] at bound
    have sub : F.card ≤ (s.filter fun x => x ∉ L ∧ x ∈ line[ℝ,p.val,i.val]).card := by
      apply card_le_card_of_injOn (fun z : ↥T => z.val)
      · intro z hz
        exact mem_filter.mpr ⟨(ht z).1, (ht z).2, on z hz⟩
      · exact fun _ _ _ _ e => Subtype.ext e
    exact large.not_ge (sub.trans bound)
  have spread (p : ↥A) : ∃ j k, value m c (param p) j ≠ value m c (param p) k := by
    by_contra! equal
    let k : ↥T := Classical.choice inferInstance
    have h := small p k
    have all : (univ.filter fun j => value m c (param p) j = value m c (param p) k) = univ :=
      filter_true_of_mem fun j _ => equal j k
    rw [all, card_univ, Fintype.card_coe] at h
    omega
  have hsize : Fintype.card ↥T = Fintype.card ↥A + 1 := by
    simp only [Fintype.card_coe]
    omega
  have count := bound_from_fibers param p_inj m c q_inj spread small hsize
  let join (z : Isolated param m c) := line[ℝ,z.val.1.val,z.val.2.val]
  -- An isolated pair determines a line meeting the whole point set in just those two points.
  have pairs (z : Isolated param m c) :
      s.filter (· ∈ join z) = {z.val.1.val, z.val.2.val} := by
    rcases z with ⟨⟨p,q⟩, lone⟩
    change s.filter (· ∈ line[ℝ,p.val,q.val]) = {p.val,q.val}
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxs, hxl⟩
      by_cases hx : x ∈ L
      · exact Or.inl (unique_base (ha p).2 (ht q).2 hx hxl)
      · let j : ↥T := ⟨x, mem_filter.mpr ⟨hxs,hx⟩⟩
        exact Or.inr (congrArg Subtype.val (lone j ((joins p q j).mp hxl)))
    · rintro (rfl | rfl)
      · exact ⟨(ha p).1, left_mem_affineSpan_pair ℝ _ _⟩
      · exact ⟨(ht q).1, right_mem_affineSpan_pair ℝ _ _⟩
  have ordinary (z : Isolated param m c) : join z ∈ O := by
    let p := z.val.1
    let q := z.val.2
    have ne : p.val ≠ q.val := fun e => (ht q).2 (e ▸ (ha p).2)
    apply mem_filter.mpr
    refine ⟨mem_ordinaryLines.mpr ⟨⟨p.val,(ha p).1,q.val,(ht q).1,ne,rfl⟩, ?_⟩,
      p.val,(ha p).1,(ha p).2,left_mem_affineSpan_pair ℝ _ _⟩
    rw [pairs]
    exact card_pair ne
  have inj : Function.Injective join := by
    rintro ⟨⟨p,q⟩,lone⟩ ⟨⟨r,t⟩,other⟩ eq
    change line[ℝ,p.val,q.val] = line[ℝ,r.val,t.val] at eq
    have hr : r.val ∈ line[ℝ,p.val,q.val] := eq ▸ left_mem_affineSpan_pair ℝ _ _
    have hrp : r = p := Subtype.ext (unique_base (ha p).2 (ht q).2 (ha r).2 hr)
    subst r
    have htl : t.val ∈ line[ℝ,p.val,q.val] := eq ▸ right_mem_affineSpan_pair ℝ _ _
    have htq : t = q := lone t ((joins p q t).mp htl)
    subst t
    rfl
  let toO (z : Isolated param m c) : ↥O := ⟨join z, ordinary z⟩
  have le := Fintype.card_le_of_injective toO (fun _ _ e => inj (congrArg Subtype.val e))
  simp only [Fintype.card_coe] at count le
  omega

end
end ExtremalOrdinaryLines

theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H2_R1.H2 := by
  intro s a b hseven _ hbalance hfree
  exact ExtremalOrdinaryLines.mixed_bound s a b hseven hbalance hfree
