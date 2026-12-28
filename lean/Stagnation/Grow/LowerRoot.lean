import Stagnation.Grow.TrialCost

/-! Recovery bound in both domains and the uniform frozen dispersion law. -/
open Set Filter Topology Tearing
noncomputable section
namespace Stagnation.Grow
variable {P k d l : ℝ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X]

def Recovery (D : Domain P k X) : Prop :=
  ∀ L : Layer P, ∀ d ∈ Ioc (0:ℝ) 1, ∃ U, D.flux U = recovery L d ∧
    D.disp U = displacement L d ∧ P*(d^3*‖D.lap U‖^2) ≤ P*(viscMajor L d k)^2

theorem inviscid_recovery (k : ℝ) : Recovery (inviscid k) := by
  intro L d hd
  exact ⟨HH.mk (recovery L d) ⟨_,disp_mem L hd.1⟩,rfl,rfl,by simp⟩

theorem viscous_recovery (hp : 0 < P) (k : ℝ) : Recovery (viscous hp k) := by
  intro L d hd
  obtain ⟨c,h⟩ := L.visc hp.ne'
  let U := HV.mk (recovery L d) ⟨_,disp_mem L hd.1⟩ _ (vtrial_eq L hd.1 h)
  refine ⟨U,rfl,rfl,?_⟩
  exact mul_le_mul_of_nonneg_left (visc_cost L hd.1 hd.2 k h) hp.le

theorem trial_cost {D : Domain P k X} (h : Recovery D) (L : Layer P)
    (hd : d ∈ Ioc (0:ℝ) 1) (hl : 0 < l) :
    ∃ U, D.cost d l U ≤ d * major L l d k (k/√d) := by
  obtain ⟨U,a,b,c⟩ := h L d hd
  refine ⟨U,?_⟩
  have dp := hd.1
  rw [Domain.cost,D.gap_eq,a,b,major]
  have g := mul_le_mul_of_nonneg_left (gap_cost L dp) (by positivity : 0 ≤ l*(1/d^2))
  rw [← mul_assoc (l*(1/d^2)),show l*(1/d^2)*d^3 = d*l by field_simp] at g
  linarith only [g,flux_cost L dp k,
    mul_le_mul_of_nonneg_left c (mul_pos dp hl).le,
    mul_le_mul_of_nonneg_left (vel_cost L dp hd.2 k) (show 0 ≤ l^2*d by positivity)]

variable (D : ∀ k : ℝ, Domain P k X)

theorem frozen_lower (hp : 0 ≤ P) (recov : ∀ k, Recovery (D k)) (b : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ k > 0, k/√d ≤ b → ∀ l : ℝ, 0 < l →
      (D k).Root d l → root P (J*(k/√d)^2) ≤ l + ε := by
  classical
  by_contra e
  let bad := fun d : ℝ => ∃ k > 0, k/√d ≤ b ∧ ∃ l : ℝ, 0 < l ∧ (D k).Root d l ∧
    l + ε < root P (J*(k/√d)^2)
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
      l + ε < root P (J*(k d/√d)^2) := by
    filter_upwards [fb] with d p
    dsimp only [k]; rw [dif_pos p]; exact p.choose_spec
  obtain ⟨s,t⟩ := bounded_pos_lim (F := F) (x := fun d => k d/√d) (C := b)
    (kb.mono fun d a => ⟨div_nonneg a.1.le (Real.sqrt_nonneg _),a.2.1⟩)
  have hj := J_pos
  have m : 0 ≤ J*s^2 := by positivity
  have v : Tendsto (fun d => root P (J*(k d/√d)^2)) F (𝓝 (root P (J*s^2))) :=
    (root_cont hp _ m).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(t.pow 2).const_mul J,Eventually.of_forall fun _ => mem_Ici.mpr (by positivity)⟩)
  have ls : ε ≤ root P (J*s^2) := by
    apply ge_of_tendsto v
    filter_upwards [kb] with d a
    obtain ⟨l,hl,-,h⟩ := a.2.2
    linarith
  let L := root P (J*s^2)-ε/2
  have lp : 0 < L := by unfold L; linarith
  have lt : L < root P (J*s^2) := sub_lt_self _ (half_pos he)
  have law : H P (root P (J*s^2)) < H P L := H_anti hp lp (root_spec hp m).1 lt
  rw [(root_spec hp m).2.2] at law
  obtain ⟨U,u,-⟩ := Layer.minimum hp lp
  have z : U.cost L + J*s^2 < 0 := by linarith
  have td : Tendsto id F (𝓝[>] (0:ℝ)) := tendsto_id.mono_right fl
  have tk : Tendsto k F (𝓝 0) := by
    have a := t.mul (td.mono_right nhdsWithin_le_nhds).sqrt
    rw [Real.sqrt_zero,mul_zero] at a
    refine a.congr' (dp.mono fun d hd => ?_)
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hd).ne'
  have limit := major_limit U td tk t L
  obtain ⟨d,hd,hk,neg,up⟩ := ((show ∀ᶠ d : ℝ in F, d ∈ Ioc 0 1 from fl (Ioc_mem_nhdsGT one_pos)).and
    (kb.and ((limit.eventually (gt_mem_nhds z)).and
    (v.eventually (gt_mem_nhds (show root P (J*s^2) < L + ε by unfold L; linarith)))))).exists
  obtain ⟨l,hl,hr,f⟩ := hk.2.2
  obtain ⟨V,g⟩ := trial_cost (recov (k d)) U hd lp
  have n := (D (k d)).negative_test hp hk.1 hd.1 lp
    (g.trans_lt (mul_neg_of_pos_of_neg hd.1 neg))
  have a := (D (k d)).bar hp hk.1 hd.1
  have hlt : l < L := by linarith only [up,f]
  exact (a.m_strictMono hl lp hlt).not_ge (n.le.trans ((a.ker_iff hl).mp hr).ge)

theorem frozen_law (hp : 0 ≤ P) (reg : ∀ k, Regular (D k)) (recov : ∀ k, Recovery (D k))
    (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ k > 0, k/√d ≤ b →
      ∃ l : ℝ, 0 < l ∧ |l - root P (J*(k/√d)^2)| ≤ ε ∧
        ∃ U, (D k).mean U = 1 ∧ (D k).Kernel d l U ∧
          ∀ z : ℂ, 0 < z.re → ∀ V, V ≠ 0 → (D k).Kernel d z V →
            z = l ∧ V = (D k).mean V • U := by
  obtain ⟨r,hr,e⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp unstable_near_zero
  have c : Continuous (fun x : ℝ => b*√x) := by fun_prop
  have s : b*√(0:ℝ) < r := by simpa
  filter_upwards [frozen_lower D hp recov b he,frozen_upper D hp reg b he,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (c.continuousAt.eventually (gt_mem_nhds s))]
    with d lo hi hd h
  have dp : 0 < d := hd
  intro k hk hkb
  have w : k ∈ Ioo 0 r := ⟨hk,((div_le_iff₀ (Real.sqrt_pos.mpr dp)).mp hkb).trans_lt h⟩
  obtain ⟨l,hl,U,hu,u,-,uniq⟩ := (D k).frozen hp hk dp (e w).2
  have n : U ≠ 0 := by intro z; rw [z,map_zero] at hu; exact zero_ne_one hu
  have q := lo k hk hkb l hl ⟨U,n,u⟩
  have t := hi k hk hkb l hl ⟨U,n,u⟩
  exact ⟨l,hl,abs_le.mpr ⟨by linarith,by linarith⟩,U,hu,u,uniq⟩

end Stagnation.Grow
