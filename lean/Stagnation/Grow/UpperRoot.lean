import Stagnation.Grow.Sublevel

/-! Upper bound on the normalized growing eigenvalue, uniform all the
way to zero scaled sheet frequency. -/
open Set Filter Topology Tearing
noncomputable section
namespace Stagnation.Grow

theorem bounded_pos_lim {ι : Type*} {F : Ultrafilter ι} {x : ι → ℝ} {C : ℝ}
    (e : ∀ᶠ i in F, 0 ≤ x i ∧ x i ≤ C) : ∃ y, Tendsto x F (𝓝 y) :=
  bounded_lim (C := C) (e.mono fun i h => by rw [Real.norm_of_nonneg h.1]; exact h.2)

variable {P l : ℝ}

theorem lower_limit {ι : Type*} {F : Ultrafilter ι} {d k : ι → ℝ} {s C : ℝ}
    {U : ι → HH} {v : ι → H1} (hp : 0 ≤ P) (hl : 0 < l) (hc : 0 < C)
    (hd : Tendsto d F (𝓝 0)) (hk : Tendsto (fun i => k i/√(d i)) F (𝓝 s))
    (h : ∀ᶠ i in F, Trial P l (d i) (k i) (U i) (v i) ∧ Bounded C (d i) (k i) (U i) (v i)) :
    J*s^2 ≤ H P l := by
  have dp := h.mono fun i a => a.1.dp
  obtain ⟨L,t,g,w,q,r⟩ := layer_limit (P := P) hd dp (U := U) (v' := v) (C := C)
    (h.mono fun i a => a.1.one) (h.mono fun i a => ⟨a.1.inv,a.1.visc⟩)
    (h.mono fun i a => ⟨a.2.trace,a.2.derivative,a.2.gap,a.2.vel,a.2.lap⟩)
  let f := fun i => HH.p1 (U i)
  have b : ∀ᶠ i in F, 0 < d i ∧ A (f i) = 1 ∧ ‖p (f i)‖^2 ≤ d i^2*(C^2+C) ∧
      ‖H1.d (err (f i))‖^2 ≤ d i*(C^2+C) := by
    filter_upwards [h] with i a
    have d0 := a.1.dp
    refine ⟨d0,a.1.one,?_,?_⟩
    · have z := pow_le_pow_left₀ (norm_nonneg _) a.2.trace 2
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg d0.le,div_pow,
        div_le_iff₀ (by positivity)] at z
      unfold f; linarith [show 0 ≤ d i^2*C by positivity]
    have z := a.2.derivative
    rw [rescale_sq d0,div_le_iff₀ d0] at z
    unfold f; linarith [show 0 ≤ d i*C^2 by positivity]
  obtain ⟨M,m⟩ := bounded_pos_lim (x := fun i => k i^2*‖H1.toL2 (f i)‖^2/d i)
    (h.mono fun i a => ⟨by have := a.1.dp; positivity,a.2.mass⟩)
  obtain ⟨D,u⟩ := bounded_pos_lim (x := fun i => rest (f i)/d i)
    (h.mono fun i a => ⟨div_nonneg (rest_nn _) a.1.dp.le,a.2.outer⟩)
  obtain ⟨W,z⟩ := bounded_pos_lim (x := fun i => ‖wcoord (d i) (mismatch (U i))‖^2)
    (h.mono fun _ a => ⟨sq_nonneg _,a.2.gap⟩)
  obtain ⟨Q,y⟩ := bounded_pos_lim (x := fun i => ‖qcoord (d i) (HH.x (U i))‖^2)
    (h.mono fun _ a => ⟨sq_nonneg _,a.2.vel⟩)
  obtain ⟨R,j⟩ := bounded_pos_lim (x := fun i => ‖rcoord (d i) (v i)‖^2)
    (h.mono fun _ a => ⟨sq_nonneg _,a.2.lap⟩)
  have ma := mass_lower (by positivity) hd b hk m
  have gr := rest_lower (u := f) (by positivity : 0 ≤ C^2+C) hd
    (b.mono fun i e => ⟨e.1,e.2.2⟩) g u
  have ws := w.lower z (Eventually.of_forall fun _ => le_rfl)
  have qs := q.lower y (Eventually.of_forall fun _ => le_rfl)
  have rs := r.lower j (Eventually.of_forall fun _ => le_rfl)
  have low : M + D + l*W + l^2*Q + P*l*R ≤ 2*L.p.re :=
    le_of_tendsto_of_tendsto
      ((((m.add u).add (z.const_mul l)).add (y.const_mul (l^2))).add (j.const_mul (P*l)))
      ((Complex.continuous_re.continuousAt.tendsto.comp t).const_mul 2)
      (h.mono fun _ a => a.1.cost)
  have law := H_ge hp hl L
  unfold Layer.cost at law
  linarith only [ma,gr,low,law,mul_le_mul_of_nonneg_left ws hl.le,
    mul_le_mul_of_nonneg_left qs (sq_nonneg l),mul_le_mul_of_nonneg_left rs (mul_nonneg hp hl.le)]

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  (D : ∀ k : ℝ, Domain P k X)

theorem frozen_upper (hp : 0 ≤ P) (reg : ∀ k, Regular (D k)) (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ k > 0, k/√d ≤ b → ∀ l : ℝ, 0 < l →
      (D k).Root d l → l ≤ root P (J*(k/√d)^2) + ε := by
  classical
  by_contra e
  let bad := fun d : ℝ => ∃ k > 0, k/√d ≤ b ∧ ∃ l : ℝ, 0 < l ∧ (D k).Root d l ∧
    root P (J*(k/√d)^2) + ε < l
  have h : ∃ᶠ d in 𝓝[>] 0, bad d := by
    rw [Filter.Frequently]
    apply mt _ e
    intro a
    filter_upwards [a] with d hd
    intro k hk hb l hl hr
    exact le_of_not_gt fun t => hd ⟨k,hk,hb,l,hl,hr,t⟩
  haveI := frequently_iff_neBot.mp h
  let F := Ultrafilter.of (𝓝[>] (0:ℝ) ⊓ 𝓟 {d | bad d})
  have fl : (F : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := (Ultrafilter.of_le _).trans inf_le_left
  have dp : ∀ᶠ d : ℝ in F, 0 < d := fl self_mem_nhdsWithin
  have fb : ∀ᶠ d in F, bad d := le_principal_iff.mp ((Ultrafilter.of_le _).trans inf_le_right)
  let k := fun d => if p : bad d then p.choose else 0
  have kb : ∀ᶠ d in F, 0 < k d ∧ k d/√d ≤ b ∧ ∃ l : ℝ, 0 < l ∧ (D (k d)).Root d l ∧
      root P (J*(k d/√d)^2) + ε < l := by
    filter_upwards [fb] with d p
    dsimp only [k]; rw [dif_pos p]; exact p.choose_spec
  obtain ⟨s,t⟩ := bounded_pos_lim (x := fun d => k d/√d) (C := b)
    (kb.mono fun d a => ⟨div_nonneg a.1.le (Real.sqrt_nonneg _),a.2.1⟩)
  have hj := J_pos
  have m : 0 ≤ J*s^2 := by positivity
  let L := root P (J*s^2)+ε/2
  have lp := (root_spec hp m).1
  have hL : 0 < L := by unfold L; positivity
  have v : Tendsto (fun d => root P (J*(k d/√d)^2)) F (𝓝 (root P (J*s^2))) :=
    (root_cont hp _ m).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(t.pow 2).const_mul J,Eventually.of_forall fun _ => mem_Ici.mpr (by positivity)⟩)
  have neg : ∀ᶠ d in F, (D (k d)).minimum d L < 0 := by
    filter_upwards [dp,kb,v.eventually (lt_mem_nhds (show L-ε < root P (J*s^2) by
      unfold L; linarith))] with d hd hk u
    obtain ⟨l,hl,hr,f⟩ := hk.2.2
    have a := (D (k d)).bar hp hk.1 hd
    have lt : L < l := by linarith only [u,f]
    exact (a.m_strictMono hL hl lt).trans_eq ((a.ker_iff hl).mp hr)
  obtain ⟨C,hc,δ,hδ,r⟩ := sublevel hp hL
  have z : ∀ᶠ d in F, ∃ U : HH, ∃ w, Trial P L d (k d) U w ∧ Bounded C d (k d) U w := by
    filter_upwards [neg,kb,show ∀ᶠ d in F, d ∈ Ioc 0 δ from fl (Ioc_mem_nhdsGT hδ)]
      with d n a hd
    obtain ⟨⟨U,hu,e⟩,-⟩ := (D (k d)).least hp a.1 hd.1 hL
    exact ⟨(D (k d)).j U,r d hd _ _ (reg _) U hu (e.trans_lt n).le⟩
  obtain ⟨U,hU⟩ := eventually_iff_exists_mem.mp z
  choose! V w hw using hU.2
  have q := lower_limit (F := F) (d := id) (k := k) (U := V) (v := w) hp hL hc
    (tendsto_id.mono_right (fl.trans nhdsWithin_le_nhds)) t
    (eventually_iff_exists_mem.mpr ⟨U,hU.1,hw⟩)
  have lt : root P (J*s^2) < L := lt_add_of_pos_right _ (half_pos he)
  exact (H_anti hp lp hL lt).not_ge ((root_spec hp m).2.2.le.trans q)

end Stagnation.Grow
