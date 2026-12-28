import Stagnation.Profile
import Stagnation.Dispersion
import Stagnation.Statement

/-! Growth coefficients and endpoint estimates. -/
open MeasureTheory Set Filter Topology Tearing
noncomputable section
namespace Stagnation
variable {P q l μ : ℝ}

theorem layerLaw (hP : 0 ≤ P) : LayerLaw P :=
  ⟨fun _ hl => Layer.minimum hP hl, fun _ hμ =>
    ⟨(root_spec hP hμ).1, (root_spec hP hμ).2.2, fun _ hl => root_unique hP hμ hl⟩⟩

def ratio (y : ℝ) := Real.Gamma ((y+5)/4) / Real.Gamma ((y+3)/4)

theorem ratio_pos {y : ℝ} (hy : 0 ≤ y) : 0 < ratio y :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))

theorem ratio_cont : ContinuousOn ratio (Ici 0) := by
  intro y hy
  have hy : 0 ≤ y := hy
  have c : ∀ a : ℝ, 0 < a → ContinuousAt (fun x : ℝ => Real.Gamma ((x+a)/4)) y :=
    fun a ha => ContinuousAt.comp (f := fun x : ℝ => (x+a)/4)
      (gamma_cont (by linarith : 0 < (y+a)/4)) (by fun_prop)
  exact ((c 5 (by norm_num)).div (c 3 (by norm_num))
    (Real.Gamma_pos_of_pos (by linarith)).ne').continuousWithinAt

theorem H_gamma (hl : 0 < l) : H 0 l =
    4*(1-l^(3/2:ℝ))/(Real.pi*l^(5/4:ℝ)) * ratio (l^(3/2:ℝ)) := by
  have hp := Real.pi_pos
  have ha := al_gt hl
  have g1 : 0 < Real.Gamma (al l + 1) := Real.Gamma_pos_of_pos (by linarith)
  have g2 : 0 < Real.Gamma (al l + 3/2) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < √l := Real.sqrt_pos.2 hl
  have h5 : 1 - l ^ (3/2:ℝ) = -4 * al l := by unfold al; ring
  have h3 : l ^ (7/4:ℝ) = √l * l ^ (5/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hl]; norm_num
  rw [H_zero hl, Hd_eq hl, h5]
  unfold vn ratio
  rw [h3, show (l ^ (3/2:ℝ) + 5)/4 = al l + 3/2 by unfold al; ring,
    show (l ^ (3/2:ℝ) + 3)/4 = al l + 1 by unfold al; ring]
  field_simp; ring

theorem root_power_bound : ∃ C > 0, ∀ P ≥ 0, ∀ μ ≥ 0, μ * root P μ ^ (5/4:ℝ) ≤ C := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0,le_rfl,one_pos.le⟩)
    (ratio_cont.mono Icc_subset_Ici_self)
  have hπ := Real.pi_pos
  have rx := ratio_pos hx.1
  refine ⟨4/Real.pi * ratio x, by positivity, fun P hP μ hμ => ?_⟩
  obtain ⟨a,b,c⟩ := root_spec hP hμ
  let t := root P μ
  have he : μ ≤ H 0 t := c.ge.trans ((H_le_Hd hP a).trans (H_zero a).ge)
  rw [H_gamma a] at he
  have y : t ^ (3/2:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg a.le _, Real.rpow_le_one a.le b (by norm_num)⟩
  have at' : 0 < t := a
  change μ * t ^ (5/4:ℝ) ≤ _
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg at'.le (5/4:ℝ))
    _ = 4/Real.pi * ((1-t^(3/2:ℝ))*ratio (t^(3/2:ℝ))) := by unfold t; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans
      (mul_le_of_le_one_left (ratio_pos y.1).le (sub_le_self 1 y.1)) (hm y)) (by positivity)

theorem root_decay : ∃ C > 0, ∀ P ≥ 0, ∀ μ ≥ 0,
    root P μ ≤ C * (1+μ)^(-(4/5):ℝ) := by
  obtain ⟨A,hA,h⟩ := root_power_bound
  refine ⟨(1+A)^(4/5:ℝ),by positivity,fun P hP μ hμ => ?_⟩
  obtain ⟨a,b,-⟩ := root_spec hP hμ
  have h1 : (root P μ)^(5/4:ℝ) ≤ 1 := Real.rpow_le_one a.le b (by norm_num)
  have e : (root P μ)^(5/4:ℝ) * (1+μ) ≤ 1+A := by linarith [h P hP μ hμ]
  have r := Real.rpow_le_rpow (by positivity) e (show (0:ℝ) ≤ 4/5 by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul a.le,
    show (5/4:ℝ)*(4/5) = 1 by norm_num, Real.rpow_one] at r
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact r

theorem mu_pos (hq : 0 < q) : 0 < mu q := by
  have := β_pos; have := J_pos; unfold mu; positivity

theorem mu_strict : StrictMonoOn mu (Ioi 0) := by
  intro x hx y _ h
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (le_of_lt hx) h (by norm_num))
    (mul_pos J_pos (Real.rpow_pos_of_pos β_pos _))

theorem rate_pos (hP : 0 ≤ P) (hq : 0 < q) : 0 < rate P q :=
  mul_pos (Real.rpow_pos_of_pos (mul_pos β_pos hq) _) (root_spec hP (mu_pos hq).le).1

theorem rate_cont (hP : 0 ≤ P) : ContinuousOn (rate P) (Ioi 0) := by
  have c : ContinuousOn mu (Ioi 0) := by unfold mu; fun_prop
  have d : ContinuousOn (fun q => (β*q) ^ (2/3:ℝ)) (Ioi 0) := by fun_prop
  exact d.mul ((root_cont hP).comp c fun _ h => (mu_pos h).le)

theorem rate_small (hP : 0 ≤ P) (hq : 0 < q) : rate P q ≤ β^(2/3:ℝ)*q^(2/3:ℝ) := by
  rw [rate, Real.mul_rpow β_pos.le hq.le]
  exact mul_le_of_le_one_right (by have := β_pos; positivity) (root_spec hP (mu_pos hq).le).2.1

theorem rate_large : ∃ C > 0, ∀ P ≥ 0, ∀ q > 0, rate P q ≤ C * q ^ (-(6/5):ℝ) := by
  obtain ⟨A,hA,h⟩ := root_decay
  have hb := β_pos; have hj := J_pos
  let D := J*β^(1/3:ℝ)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨β^(2/3:ℝ)*A*D^(-(4/5):ℝ),by positivity,fun P hP q hq => ?_⟩
  have hm := mu_pos hq
  have r : root P (mu q) ≤ A * mu q ^ (-(4/5):ℝ) := by
    refine (h P hP _ hm.le).trans (mul_le_mul_of_nonneg_left ?_ hA.le)
    exact Real.rpow_le_rpow_of_nonpos hm (by linarith) (by norm_num)
  refine (mul_le_mul_of_nonneg_left r
    (show 0 ≤ (β*q)^(2/3:ℝ) by positivity)).trans (le_of_eq ?_)
  change (β*q)^(2/3:ℝ)*(A * (D*q^(7/3:ℝ))^(-(4/5):ℝ)) = _
  rw [Real.mul_rpow hb.le hq.le,Real.mul_rpow hd.le (by positivity), ← Real.rpow_mul hq.le]
  have e : q^(2/3:ℝ) * q^((7/3:ℝ)*(-(4/5))) = q^(-(6/5):ℝ) := by
    rw [← Real.rpow_add hq]; norm_num
  rw [← e]; ring

theorem rate_zero (hP : 0 ≤ P) : Tendsto (rate P) (𝓝[>] 0) (𝓝 0) := by
  have c := (Real.continuousAt_rpow_const 0 (2/3) (Or.inr (by norm_num))).tendsto
  rw [Real.zero_rpow (by norm_num)] at c
  have ev : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  refine squeeze_zero' (ev.mono fun _ h => (rate_pos hP h).le)
    (ev.mono fun _ h => rate_small hP h) ?_
  simpa using (c.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul (β^(2/3:ℝ))

theorem rate_top (hP : 0 ≤ P) : Tendsto (rate P) atTop (𝓝 0) := by
  obtain ⟨C,-,h⟩ := rate_large
  refine squeeze_zero' ((eventually_gt_atTop 0).mono fun _ h => (rate_pos hP h).le)
    ((eventually_gt_atTop 0).mono fun q hq => h P hP q hq) ?_
  simpa using (tendsto_rpow_neg_atTop (show (0:ℝ) < 6/5 by norm_num)).const_mul C

end Stagnation
