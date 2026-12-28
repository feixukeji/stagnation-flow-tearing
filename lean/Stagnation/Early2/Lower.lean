import Stagnation.Early2.Momentum

/-! Quantitative contradiction and reconstruction of the lower bound
for the physical operator on a single positive frequency. -/
open Set Filter Topology Tearing
open Stagnation.Comoving Stagnation.All
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.Early2
variable {P S K k t u ε M : ℝ} {y : ℝ → Tear}

theorem contradiction_estimate (hp : 0 ≤ P) (h : Scale S K t k)
    (d : Differential Wave.Even H10 P S K (data k) y)
    (f : ∀ u ∈ Icc 0 t, Flat k (clock u) M ε (y (clock u))) :
    β ≤ (12*Real.exp 2 + momentumError P M)*ε := by
  let v := testD h.k0
  let ψ := fun u => probeL h.k0 (c S K (clock u))
  let z := fun u => lapPair S K u v (y (clock u)).2
  let R := fun u => vortRate P S K u (y (clock u)) v (ψ u)
  let F := fun u : ℝ => ((k^2:ℝ):ℂ) * (z u - (u:ℂ)*((K:ℂ)*β))
  let g := fun u : ℝ => ((k^2:ℝ):ℂ) * (R u - (K:ℂ)*β)
  have cψ : Continuous ψ := ((Complex.continuous_ofReal.comp ((c_cont S K).comp clock_cont)).smul
    continuous_const).sub continuous_const
  have deriv : ∀ u ∈ Icc 0 t, HasDerivWithinAt F (g u) (Ici 0) u := by
    intro u hu
    have a := physical_vorticity h.S0 h.K0 d v cψ (fun _ _ => probe_lap h.k0 _) hu.1
    have i : HasDerivAt (fun u : ℝ => (u:ℂ)*((K:ℂ)*β)) ((K:ℂ)*β) u :=
      ((hasDerivAt_id' u).ofReal_comp.mul_const _).congr_deriv (by simp)
    exact (a.fun_sub i.hasDerivWithinAt).const_mul _
  have a := variation h.t0 deriv
    (fun s hs => h.vort_bound hp hs (f s hs) (trace_one h d f hs)) ⟨h.t0.le,le_rfl⟩
  have zero : F 0 = 0 := by
    simp [F,z,lapPair,show clock 0 = 0 by simp [clock],d.1,data]
  have e : F t = ((k^2:ℝ):ℂ)*z t - (β:ℂ) := by
    have i : ((k^2:ℝ):ℂ)*((t:ℂ)*((K:ℂ)*β)) = β := by
      have p : k^2*(t*(K*β)) = β := by linarith only [congrArg (· * β) h.phase]
      exact_mod_cast p
    unfold F
    rw [mul_sub,i]
  rw [zero,sub_zero,e,norm_sub_rev] at a
  have b := norm_le_norm_sub_add (β:ℂ) (((k^2:ℝ):ℂ)*z t)
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg β_pos.le,
    Real.norm_of_nonneg (sq_nonneg _)] at b
  have r := (h.probe_bounds ⟨h.t0.le,le_rfl⟩ (f t ⟨h.t0.le,le_rfl⟩)).1
  change k^2*‖z t‖ ≤ _ at r
  linarith only [a,b,r]

theorem trial_lower (hp : 0 ≤ P) :
    ∃ ε ∈ Ioc (0:ℝ) 1, ∀ {S K t k : ℝ}, Scale S K t k → k ≤ ε^2 →
      ∀ {y : ℝ → Tear}, Differential Wave.Even H10 P S K (data k) y →
      ∃ u ∈ Icc 0 t, ε^4 < k^4 * total S K (clock u) (y (clock u)) := by
  obtain ⟨M,hm,D,hd,v⟩ := flat_trial hp
  let C := 12*Real.exp 2+momentumError P M
  have dp := one_pos.trans_le hd
  have bp := β_pos
  have cp : 0 < C := by
    have a := forceError_pos hm
    unfold C momentumError traceBound fluxBound
    positivity
  let ε := min (1/D) (β/(2*C*D))
  have pe : 0 < ε := lt_min (by positivity) (by positivity)
  have e1 : D*ε ≤ 1 := by
    rw [mul_comm]; exact (le_div_iff₀ dp).mp (min_le_left _ _)
  have e2 := (le_div_iff₀ (by positivity : 0 < 2*C*D)).mp
    (show ε ≤ β/(2*C*D) from min_le_right _ _)
  have e : ε ∈ Ioc (0:ℝ) 1 := ⟨pe,(le_mul_of_one_le_left pe.le hd).trans e1⟩
  refine ⟨ε,e,?_⟩
  intro S K t k h a y d
  by_contra! g
  have b := contradiction_estimate hp h d (v h e1 d ⟨e,a,g⟩)
  change β ≤ C*(D*ε) at b
  linarith only [bp,b,e2]

theorem trial_gain (hp : 0 ≤ P) (h : Scale S K t k) :
    ∃ y : ℝ → Tear, Differential Wave.Even H10 P S K (data k) y ∧
      ∀ u ≥ 0, total S K (clock u) (y (clock u)) ≤ gain P S K u^2*k := by
  let L := Wave.toBlocks (Wave.κ_pos h.S0 h.K0 0)
  let v : Wave.Initial S K := L.symm (data k,0)
  have e : L v = (data k,0) := L.apply_symm_apply _
  obtain ⟨w,a,b,j⟩ := Wave.block_of_solves h.S0 h.K0 ((Wave.wellposed hp h.S0 h.K0 v).1)
  change Differential Wave.Even H10 P S K (L v).1 _ at a
  rw [e] at a
  refine ⟨fun u => (w u).1,a,fun u hu => ?_⟩
  have i := pow_le_pow_left₀ (norm_nonneg _) ((Wave.evolution P S K u).le_opNorm v) 2
  have z := Wave.initial_norm h.S0 h.K0 v
  change ‖v‖^2 = 2*(physicalSq S K 0 (L v).1 + physicalSq S K 0 (L v).2) at z
  rw [e,physical_zero,physical_zero,h.total_ini] at z
  simp only [total,Prod.snd_zero,Prod.fst_zero,en,map_zero,norm_zero,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero] at z
  dsimp only at j
  rw [j u hu,Wave.rec_energy h.S0 h.K0 hu,mul_pow,z] at i
  have r : total S K (clock u) (w (clock u)).1 ≤ physicalSq S K u (w (clock u)).1 :=
    le_mul_of_one_le_left (total_nn _ _ _ _) (Real.one_le_exp hu)
  unfold gain
  linarith only [i,r,physical_nn S K u (w (clock u)).2]

theorem short_compare (hu : 1 ≤ tau S t) :
    (tau S t ^ (-(1/3):ℝ))^5 * shortScale S t ^ 2 ≤ 4 := by
  have p := one_pos.trans_le hu
  have i : shortScale S t ≤ 2*tau S t^(5/6:ℝ) := by
    change (1+tau S t) ^ (5/6:ℝ) ≤ _
    refine (Real.rpow_le_rpow (by positivity)
      (by linarith : 1+tau S t ≤ 2*tau S t) (by norm_num : (0:ℝ) ≤ 5/6)).trans ?_
    rw [Real.mul_rpow (by norm_num) p.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (5/6:ℝ) ≤ 1)).trans (Real.rpow_one _).le) (by positivity)
  have n : 0 ≤ shortScale S t := Real.rpow_nonneg (by change 0 ≤ 1 + tau S t; positivity) _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n i 2) (by positivity :
    0 ≤ (tau S t ^ (-(1/3):ℝ))^5)).trans ?_
  rw [mul_pow,mul_left_comm,← Real.rpow_mul_natCast p.le,← Real.rpow_mul_natCast p.le,
    ← Real.rpow_add p]; norm_num

theorem shortLower (hp : 0 ≤ P) : ShortLower P := by
  obtain ⟨ε,e,v⟩ := trial_lower hp
  have p := e.1
  have r := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).eventually
    (gt_mem_nhds (pow_pos p 2))
  obtain ⟨L,hL⟩ := eventually_atTop.mp (r.and (eventually_ge_atTop 1))
  refine ⟨ε^2/2,by positivity,L,(hL L le_rfl).2,?_⟩
  filter_upwards [eventually_gt_atTop 0] with S hs
  intro t ht hw hu
  obtain ⟨k0,g⟩ := hL (tau S t) hu
  have h := trial_scale hs ht.1 hw g
  obtain ⟨y,d,b⟩ := trial_gain hp h
  obtain ⟨u,i,j⟩ := v h k0.le d
  refine ⟨trialK S t,h.K0,u,i,?_⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (pow_pos h.k0 5)
  unfold gain at b
  linarith only [j,mul_le_mul_of_nonneg_left (b u i.1) (pow_nonneg h.k0.le 4),
    mul_le_mul_of_nonneg_left (short_compare g) (pow_nonneg p.le 4)]

end Stagnation.Early2
