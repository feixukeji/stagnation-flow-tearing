import Stagnation.OuterLimit
open MeasureTheory Set Filter Topology Tearing
open scoped InnerProductSpace
noncomputable section
namespace Stagnation

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem scaled_zero : Tendsto (fun k : ℝ => (k:ℂ)^2) (𝓝[>] 0) (𝓝 0) := by
  simpa using (Complex.continuous_ofReal.tendsto 0).pow 2 |>.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem amplitude_limit (w : Mean) :
    Tendsto (fun k => w.A (rescaled k)) (𝓝[>] 0) (𝓝 (1 / (J:ℂ))) := by
  have h := (scaled_zero.const_sub 1).sub (remnant_zero w (H1.toL2 profile))
  have z : (J:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr J_pos.ne'
  rw [sub_zero, sub_zero] at h
  refine (h.div_const (J:ℂ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have a : ⟪H1.toL2 profile, H1.toL2 profile⟫ = (J:ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,← profile_norm]; push_cast; rfl
  rw [remnant,map_sub,map_smul,inner_sub_right,inner_smul_right,a,
    rescaled_mass hk,sub_sub_cancel,mul_div_cancel_right₀ _ z]

/-- The weak limit of k² eₖ is G/J. -/
theorem outer_weak_limit (g : L2) :
    Tendsto (fun k : ℝ => (k:ℂ)^2 * ⟪g,H1.toL2 (outerFlux k)⟫)
      (𝓝[>] 0) (𝓝 (1 / (J:ℂ) * ⟪g,H1.toL2 profile⟫)) := by
  obtain ⟨w⟩ := Mean.exists_mean
  have h := ((remnant_zero w g).add
    ((amplitude_limit w).mul_const ⟪g,H1.toL2 profile⟫)).add
    (scaled_zero.mul_const ⟪g,H1.toL2 (outerFlux 1)⟫)
  rw [zero_add,zero_mul,add_zero] at h
  exact h.congr fun k => by
    simp only [remnant,map_sub,map_smul,inner_sub_right,inner_smul_right,
      sub_add_cancel,rescaled]
    ring

theorem slope_limit :
    Tendsto (fun k => k^2*slopeD k) (𝓝[>] 0) (𝓝 (1/J)) := by
  have a : ⟪H1.toL2 (outerFlux 1),H1.toL2 profile⟫ = 1 := by
    have b := outer_mass one_pos
    simp only [Complex.ofReal_one,one_pow,one_mul] at b
    rw [← inner_conj_symm,b,map_one]
  have h := (scaled_zero.mul_const (slopeD 1:ℂ)).add
    ((scaled_zero.const_sub 1).mul (outer_weak_limit (H1.toL2 (outerFlux 1))))
  rw [zero_mul,sub_zero,a,mul_one,one_mul,zero_add] at h
  have z : Tendsto (fun k : ℝ => ((k^2*slopeD k:ℝ):ℂ)) (𝓝[>] 0) (𝓝 (((1/J:ℝ):ℂ))) := by
    push_cast
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [slope_diff hk]; ring
  exact Complex.continuous_re.continuousAt.tendsto.comp z

def tearingIndex (k : ℝ) := 2*slopeD k

theorem inverse_square :
    Tendsto (fun k => tearingIndex k / (2/(J*k^2))) (𝓝[>] 0) (𝓝 1) := by
  have h := slope_limit.const_mul J
  rw [mul_one_div,div_self J_pos.ne'] at h
  exact h.congr fun k => by rw [tearingIndex,div_div_eq_mul_div]; ring

/-- Physical-space outer ODE and boundary conditions. -/
theorem outer_ode {k : ℝ} (hk : 0 < k) :
    H1.f (outerFlux k) 0 = 1 ∧
    Tendsto (H1.f (outerFlux k)) atTop (𝓝 0) ∧
    H1.f (outerSlope k) 0 = (tearingIndex k : ℂ) / 2 ∧
    ∀ x > 0, HasDerivAt (H1.f (outerFlux k)) (H1.f (outerSlope k) x) x ∧
      HasDerivAt (H1.f (outerSlope k))
        (((k:ℂ)^2 - V x)*H1.f (outerFlux k) x) x := by
  have o := outer_spec hk
  refine ⟨o.e0,H1.f_tendsto _,by rw [outerSlope_trace hk,tearingIndex]; push_cast; ring,
    fun x hx => ⟨H1.hasDerivAt o.h1 hx,?_⟩⟩
  have c : Continuous (fun x => ((k:ℂ)^2 - V x)*H1.f (outerFlux k) x) :=
    (continuous_const.sub (Complex.continuous_ofReal.comp V_cont)).mul (H1.f_continuous _)
  refine H1.hasDerivAt_of_cont c ?_ hx
  rw [o.h2]
  filter_upwards [Lp.coeFn_sub ((k:ℂ)^2 • H1.toL2 (outerFlux k))
    (mulL V (H1.toL2 (outerFlux k))), Lp.coeFn_smul ((k:ℂ)^2) (H1.toL2 (outerFlux k)),
    mulL_ae bddV (H1.toL2 (outerFlux k)),H1.ae_eq (outerFlux k)] with x h h' h'' e
  simp only [h,Pi.sub_apply,h',Pi.smul_apply,smul_eq_mul,h'',e,sub_mul]

end Stagnation
