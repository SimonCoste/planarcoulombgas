module

public import Hyperu.Minorant.SineBarrier

@[expose] public section

/-!
# The sine barrier.

On each open half-gap, `P(s) / (s - m)²` is a sum of log-concave factors, so it
stays above the smaller of the nodal constant `Q_m` and the value at the far
endpoint.
-/

open Finset Filter
open scoped Topology

namespace Hyperu.Minorant

lemma concaveOn_sum {ι : Type*} [DecidableEq ι] {D : Set ℝ} (hD : Convex ℝ D) (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, ConcaveOn ℝ D (f i)) :
    ConcaveOn ℝ D (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction with
  | empty =>
    simpa using concaveOn_const (0 : ℝ) hD
  | insert i s hi ih =>
    have hhead : i ∈ insert i s := mem_insert_self _ _
    have htail : ∀ j ∈ s, ConcaveOn ℝ D (f j) := fun j hj => hf j (mem_insert_of_mem hj)
    convert (hf i hhead).add (ih htail) using 1
    funext x
    rw [Finset.sum_insert hi, Pi.add_apply]

/-- The logarithm of the normalized product, away from the node. -/
lemma log_ratio_split {m : ℕ} (hm : m ∈ shellResidues) {s : ℝ}
    (hsin : ∀ a ∈ shellResidues, Real.sin (minorantKappa * (s - a)) ≠ 0)
    (hs : s ≠ (m : ℝ)) :
    Real.log (minorantP s / (s - (m : ℝ)) ^ 2) =
      Real.log ((4 : ℝ) ^ 15) +
        ∑ a ∈ shellResidues.erase m,
          Real.log (Real.sin (minorantKappa * (s - a)) ^ 2) +
        (Real.log (Real.sin (minorantKappa * (s - m)) ^ 2) -
          Real.log ((s - (m : ℝ)) ^ 2)) := by
  have hfactor : ∀ a ∈ shellResidues,
      (2 * Real.sin (minorantKappa * (s - a))) ^ 2 =
        4 * Real.sin (minorantKappa * (s - a)) ^ 2 := by
    intro a _
    ring
  have hP : minorantP s =
      (4 : ℝ) ^ 15 * ∏ a ∈ shellResidues, Real.sin (minorantKappa * (s - a)) ^ 2 := by
    unfold minorantP
    rw [prod_congr rfl hfactor, prod_mul_distrib, prod_const, shellResidues_card]
  have hsplit : ∏ a ∈ shellResidues, Real.sin (minorantKappa * (s - a)) ^ 2 =
      Real.sin (minorantKappa * (s - m)) ^ 2 *
        ∏ a ∈ shellResidues.erase m, Real.sin (minorantKappa * (s - a)) ^ 2 := by
    simpa using (mul_prod_erase shellResidues
      (fun a => Real.sin (minorantKappa * (s - a)) ^ 2) hm).symm
  have hpos4 : (4 : ℝ) ^ 15 ≠ 0 := pow_ne_zero 15 (by norm_num)
  have hposProd : (∏ a ∈ shellResidues.erase m,
      Real.sin (minorantKappa * (s - a)) ^ 2) ≠ 0 := by
    refine prod_ne_zero_iff.mpr ?_
    intro a ha
    exact pow_ne_zero 2 (hsin a (mem_of_mem_erase ha))
  have hposSin : Real.sin (minorantKappa * (s - m)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (hsin m hm)
  have hden : (s - (m : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hs)
  rw [hP, hsplit]
  have hquot : ((4 : ℝ) ^ 15 *
        (Real.sin (minorantKappa * (s - m)) ^ 2 *
          ∏ a ∈ shellResidues.erase m, Real.sin (minorantKappa * (s - a)) ^ 2)) /
        (s - (m : ℝ)) ^ 2 =
      (4 : ℝ) ^ 15 *
        (∏ a ∈ shellResidues.erase m, Real.sin (minorantKappa * (s - a)) ^ 2) *
        (Real.sin (minorantKappa * (s - m)) ^ 2 / (s - (m : ℝ)) ^ 2) := by
    field_simp [hden]
  rw [hquot, Real.log_mul (mul_ne_zero hpos4 hposProd)
      (div_ne_zero hposSin hden),
    Real.log_mul hpos4 hposProd, Real.log_prod (fun a ha => pow_ne_zero 2 (hsin a (mem_of_mem_erase ha))),
    Real.log_div hposSin hden]

lemma concaveOn_congr {D : Set ℝ} {f g : ℝ → ℝ} (hf : ConcaveOn ℝ D f) (h : Set.EqOn f g D) :
    ConcaveOn ℝ D g := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hx' : g x = f x := (h hx).symm
  have hy' : g y = f y := (h hy).symm
  have hxy : p • x + q • y ∈ D := hf.1 hx hy hp hq hpq
  have hcomb : g (p • x + q • y) = f (p • x + q • y) := (h hxy).symm
  rw [hx', hy', hcomb, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact hf.2 hx hy hp hq hpq

/-- `log(P(s)/(s-m)²)` is concave on a compact segment of an open half-gap. -/
lemma logRatio_concave {m : ℕ} {a b : ℝ} (hm : m ∈ shellResidues)
    (hright : ∀ s ∈ Set.Icc a b, (m : ℝ) < s)
    (hsin : ∀ s ∈ Set.Icc a b, ∀ c ∈ shellResidues,
      Real.sin (minorantKappa * (s - c)) ≠ 0)
    (hsπ : ∀ s ∈ Set.Icc a b, minorantKappa * (s - (m : ℝ)) < Real.pi) :
    ConcaveOn ℝ (Set.Icc a b) (fun s => Real.log (minorantP s / (s - (m : ℝ)) ^ 2)) := by
  let other : ℝ → ℝ := fun s =>
    ∑ c ∈ shellResidues.erase m, Real.log (Real.sin (minorantKappa * (s - c)) ^ 2)
  let sinc : ℝ → ℝ := fun s =>
    Real.log (Real.sin (minorantKappa * (s - m)) ^ 2) - Real.log ((s - (m : ℝ)) ^ 2)
  have hother : ConcaveOn ℝ (Set.Icc a b) other := by
    refine concaveOn_sum (convex_Icc a b) _ _ ?_
    intro c hc
    exact logSinSq_concave (fun s hs => hsin s hs c (mem_of_mem_erase hc))
  have hsinc : ConcaveOn ℝ (Set.Icc a b) sinc :=
    sincLog_concave hright (fun s hs => hsin s hs m hm) hsπ
  have hconst : ConcaveOn ℝ (Set.Icc a b) (fun _ : ℝ => Real.log ((4 : ℝ) ^ 15)) :=
    concaveOn_const _ (convex_Icc a b)
  have hsum : ConcaveOn ℝ (Set.Icc a b) (fun s => Real.log ((4 : ℝ) ^ 15) + other s + sinc s) :=
    (hconst.add hother).add hsinc
  refine concaveOn_congr hsum ?_
  intro s hs
  simpa [other, sinc] using
    (log_ratio_split hm (fun c hc => hsin s hs c hc) (hright s hs).ne').symm

/-- On a half-gap the normalized product stays above both endpoint values. -/
lemma halfGap_lower {m : ℕ} {b s : ℝ} (hm : m ∈ shellResidues)
    (_hmb : (m : ℝ) < b) (hms : (m : ℝ) < s) (hsb : s ≤ b)
    (hsin : ∀ t, (m : ℝ) < t → t ≤ b → ∀ c ∈ shellResidues,
      Real.sin (minorantKappa * (t - c)) ≠ 0)
    (hsπ : ∀ t, (m : ℝ) < t → t ≤ b → minorantKappa * (t - (m : ℝ)) < Real.pi)
    (hQ : 0 < minorantQN m)
    (hrb : 0 < minorantP b / (b - (m : ℝ)) ^ 2) :
    min (minorantQN m) (minorantP b / (b - (m : ℝ)) ^ 2) ≤
      minorantP s / (s - (m : ℝ)) ^ 2 := by
  set rb : ℝ := minorantP b / (b - (m : ℝ)) ^ 2
  set rs : ℝ := minorantP s / (s - (m : ℝ)) ^ 2
  have hrs : 0 < rs := by
    have hden : 0 < (s - (m : ℝ)) ^ 2 := by positivity
    have hP : 0 < minorantP s := by
      unfold minorantP
      refine Finset.prod_pos ?_
      intro c hc
      have hne := hsin s hms hsb c hc
      have : 0 < (2 * Real.sin (minorantKappa * (s - c))) ^ 2 := by positivity
      exact this
    exact div_pos hP hden
  have hlog : min (Real.log (minorantQN m)) (Real.log rb) ≤ Real.log rs := by
    by_contra hlt
    have hlt' : Real.log rs < min (Real.log (minorantQN m)) (Real.log rb) := lt_of_not_ge hlt
    have hboth := lt_min_iff.mp hlt'
    have hltQ : Real.log rs < Real.log (minorantQN m) := hboth.1
    have hltb : Real.log rs < Real.log rb := hboth.2
    have hrightFilter : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 ({0}ᶜ) :=
      nhdsWithin_mono _ fun u hu => ne_of_gt hu
    have hsub : Tendsto (fun t : ℝ => t - (m : ℝ))
        (nhdsWithin ((m : ℕ) : ℝ) (Set.Ioi ((m : ℕ) : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous fun t : ℝ => t - (m : ℝ) := continuous_id.sub continuous_const
        simpa [nhdsWithin] using (hcont.tendsto ((m : ℕ) : ℝ)).mono_left inf_le_left
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa [Set.mem_Ioi] using ht
    have hcomp := ((minorantQN_tendsto hm).mono_left hrightFilter).comp hsub
    have hratio : Tendsto (fun t : ℝ => minorantP t / (t - (m : ℝ)) ^ 2)
        (nhdsWithin ((m : ℕ) : ℝ) (Set.Ioi ((m : ℕ) : ℝ))) (nhds (minorantQN m)) := by
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      have htm : ((m : ℕ) : ℝ) + (t - (m : ℝ)) = t := by ring
      simp [htm]
    have hlogtend := (Real.continuousAt_log hQ.ne').tendsto.comp hratio
    have hgt : ∀ᶠ t in nhdsWithin ((m : ℕ) : ℝ) (Set.Ioi ((m : ℕ) : ℝ)), (m : ℝ) < t :=
      eventually_of_mem self_mem_nhdsWithin fun t ht => by simpa [Set.mem_Ioi] using ht
    have hlt_s : ∀ᶠ t in nhds ((m : ℕ) : ℝ), t < s :=
      eventually_of_mem (Iio_mem_nhds hms) fun t ht => by simpa [Set.mem_Iio] using ht
    have hbelow :=
      (hgt.and (hlt_s.filter_mono inf_le_left)).and (hlogtend.eventually (Ioi_mem_nhds hltQ))
    obtain ⟨a, ⟨ha_gt, ha_lt⟩, ha_log⟩ := hbelow.exists
    simp only [Function.comp_apply] at ha_log
    have hab : a ≤ b := le_of_lt (lt_of_lt_of_le ha_lt hsb)
    have hs_mem : s ∈ Set.Icc a b := ⟨ha_lt.le, hsb⟩
    have hconc := logRatio_concave (a := a) (b := b) hm
      (fun t ht => lt_of_lt_of_le ha_gt ht.1)
      (fun t ht c hc => hsin t (lt_of_lt_of_le ha_gt ht.1) ht.2 c hc)
      (fun t ht => hsπ t (lt_of_lt_of_le ha_gt ht.1) ht.2)
    have hmin := concaveOn_Icc_min hab hconc hs_mem
    have hfb : Real.log rs < Real.log (minorantP b / (b - (m : ℝ)) ^ 2) := by
      simpa [rb] using hltb
    have hfs : Real.log (minorantP s / (s - (m : ℝ)) ^ 2) = Real.log rs := rfl
    rw [hfs] at hmin
    exact not_le_of_gt (lt_min ha_log hfb) hmin
  have hposmin : 0 < min (minorantQN m) rb := lt_min hQ hrb
  rw [← Real.log_le_log_iff hposmin hrs]
  have hlogmin : Real.log (min (minorantQN m) rb) =
      min (Real.log (minorantQN m)) (Real.log rb) := by
    rcases le_total (minorantQN m) rb with hle | hle
    · rw [min_eq_left hle, min_eq_left ((Real.log_le_log_iff hQ hrb).mpr hle)]
    · rw [min_eq_right hle, min_eq_right ((Real.log_le_log_iff hrb hQ).mpr hle)]
  rw [hlogmin]
  exact hlog

/-- `log(P(s)/(s-m)²)` is concave on a compact segment to the left of a node. -/
lemma logRatio_concave_left {m : ℕ} {a b : ℝ} (hm : m ∈ shellResidues)
    (hleft : ∀ s ∈ Set.Icc a b, s < (m : ℝ))
    (hsin : ∀ s ∈ Set.Icc a b, ∀ c ∈ shellResidues,
      Real.sin (minorantKappa * (s - c)) ≠ 0)
    (hsπ : ∀ s ∈ Set.Icc a b, minorantKappa * ((m : ℝ) - s) < Real.pi) :
    ConcaveOn ℝ (Set.Icc a b) (fun s => Real.log (minorantP s / (s - (m : ℝ)) ^ 2)) := by
  let other : ℝ → ℝ := fun s =>
    ∑ c ∈ shellResidues.erase m, Real.log (Real.sin (minorantKappa * (s - c)) ^ 2)
  let sinc : ℝ → ℝ := fun s =>
    Real.log (Real.sin (minorantKappa * (s - m)) ^ 2) - Real.log ((s - (m : ℝ)) ^ 2)
  have hother : ConcaveOn ℝ (Set.Icc a b) other := by
    refine concaveOn_sum (convex_Icc a b) _ _ ?_
    intro c hc
    exact logSinSq_concave (fun s hs => hsin s hs c (mem_of_mem_erase hc))
  have hsinc : ConcaveOn ℝ (Set.Icc a b) sinc :=
    sincLog_concave_left hleft (fun s hs => hsin s hs m hm) hsπ
  have hconst : ConcaveOn ℝ (Set.Icc a b) (fun _ : ℝ => Real.log ((4 : ℝ) ^ 15)) :=
    concaveOn_const _ (convex_Icc a b)
  have hsum : ConcaveOn ℝ (Set.Icc a b) (fun s => Real.log ((4 : ℝ) ^ 15) + other s + sinc s) :=
    (hconst.add hother).add hsinc
  refine concaveOn_congr hsum ?_
  intro s hs
  simpa [other, sinc] using
    (log_ratio_split hm (fun c hc => hsin s hs c hc) (hleft s hs).ne).symm

/-- On a half-gap to the left of a node, the normalized product stays above both ends. -/
lemma halfGap_lower_left {m : ℕ} {b s : ℝ} (hm : m ∈ shellResidues)
    (_hbm : b < (m : ℝ)) (hsm : s < (m : ℝ)) (hbs : b ≤ s)
    (hsin : ∀ t, b ≤ t → t < (m : ℝ) → ∀ c ∈ shellResidues,
      Real.sin (minorantKappa * (t - c)) ≠ 0)
    (hsπ : ∀ t, b ≤ t → t < (m : ℝ) → minorantKappa * ((m : ℝ) - t) < Real.pi)
    (hQ : 0 < minorantQN m)
    (hrb : 0 < minorantP b / (b - (m : ℝ)) ^ 2) :
    min (minorantQN m) (minorantP b / (b - (m : ℝ)) ^ 2) ≤
      minorantP s / (s - (m : ℝ)) ^ 2 := by
  set rb : ℝ := minorantP b / (b - (m : ℝ)) ^ 2
  set rs : ℝ := minorantP s / (s - (m : ℝ)) ^ 2
  have hrs : 0 < rs := by
    have hden : 0 < (s - (m : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hsm.ne)
    have hP : 0 < minorantP s := by
      unfold minorantP
      refine Finset.prod_pos ?_
      intro c hc
      have hne := hsin s hbs hsm c hc
      have : 0 < (2 * Real.sin (minorantKappa * (s - c))) ^ 2 := by positivity
      exact this
    exact div_pos hP hden
  have hlog : min (Real.log (minorantQN m)) (Real.log rb) ≤ Real.log rs := by
    by_contra hlt
    have hlt' : Real.log rs < min (Real.log (minorantQN m)) (Real.log rb) := lt_of_not_ge hlt
    have hboth := lt_min_iff.mp hlt'
    have hltQ : Real.log rs < Real.log (minorantQN m) := hboth.1
    have hltb : Real.log rs < Real.log rb := hboth.2
    have hleftFilter : nhdsWithin (0 : ℝ) (Set.Iio 0) ≤ nhdsWithin 0 ({0}ᶜ) :=
      nhdsWithin_mono _ fun u hu => ne_of_lt hu
    have hsub : Tendsto (fun t : ℝ => t - (m : ℝ))
        (nhdsWithin ((m : ℕ) : ℝ) (Set.Iio ((m : ℕ) : ℝ)))
        (nhdsWithin 0 (Set.Iio 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous fun t : ℝ => t - (m : ℝ) := continuous_id.sub continuous_const
        simpa [nhdsWithin] using (hcont.tendsto ((m : ℕ) : ℝ)).mono_left inf_le_left
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa [Set.mem_Iio] using ht
    have hcomp := ((minorantQN_tendsto hm).mono_left hleftFilter).comp hsub
    have hratio : Tendsto (fun t : ℝ => minorantP t / (t - (m : ℝ)) ^ 2)
        (nhdsWithin ((m : ℕ) : ℝ) (Set.Iio ((m : ℕ) : ℝ))) (nhds (minorantQN m)) := by
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      have htm : ((m : ℕ) : ℝ) + (t - (m : ℝ)) = t := by ring
      simp [htm]
    have hlogtend := (Real.continuousAt_log hQ.ne').tendsto.comp hratio
    have hlt_m : ∀ᶠ t in nhdsWithin ((m : ℕ) : ℝ) (Set.Iio ((m : ℕ) : ℝ)), t < (m : ℝ) :=
      eventually_of_mem self_mem_nhdsWithin fun t ht => by simpa [Set.mem_Iio] using ht
    have hgt_s : ∀ᶠ t in nhds ((m : ℕ) : ℝ), s < t :=
      eventually_of_mem (Ioi_mem_nhds hsm) fun t ht => by simpa [Set.mem_Ioi] using ht
    have hbelow :=
      (hlt_m.and (hgt_s.filter_mono inf_le_left)).and (hlogtend.eventually (Ioi_mem_nhds hltQ))
    obtain ⟨p, ⟨hp_lt, hp_gt⟩, hp_log⟩ := hbelow.exists
    simp only [Function.comp_apply] at hp_log
    have hbp : b ≤ p := le_trans hbs hp_gt.le
    have hs_mem : s ∈ Set.Icc b p := ⟨hbs, hp_gt.le⟩
    have hconc := logRatio_concave_left (a := b) (b := p) hm
      (fun t ht => lt_of_le_of_lt ht.2 hp_lt)
      (fun t ht c hc => hsin t ht.1 (lt_of_le_of_lt ht.2 hp_lt) c hc)
      (fun t ht => hsπ t ht.1 (lt_of_le_of_lt ht.2 hp_lt))
    have hmin := concaveOn_Icc_min hbp hconc hs_mem
    have hfb : Real.log rs < Real.log (minorantP b / (b - (m : ℝ)) ^ 2) := by
      simpa [rb] using hltb
    have hfs : Real.log (minorantP s / (s - (m : ℝ)) ^ 2) = Real.log rs := rfl
    rw [hfs] at hmin
    exact not_le_of_gt (lt_min hfb hp_log) hmin
  have hposmin : 0 < min (minorantQN m) rb := lt_min hQ hrb
  rw [← Real.log_le_log_iff hposmin hrs]
  have hlogmin : Real.log (min (minorantQN m) rb) =
      min (Real.log (minorantQN m)) (Real.log rb) := by
    rcases le_total (minorantQN m) rb with hle | hle
    · rw [min_eq_left hle, min_eq_left ((Real.log_le_log_iff hQ hrb).mpr hle)]
    · rw [min_eq_right hle, min_eq_right ((Real.log_le_log_iff hrb hQ).mpr hle)]
  rw [hlogmin]
  exact hlog

end Hyperu.Minorant
