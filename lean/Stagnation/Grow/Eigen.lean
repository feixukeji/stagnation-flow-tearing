import Stagnation.Grow.Graph

/-! Passing from a pencil kernel to the generator. In the viscous
case surjectivity of the Dirichlet Laplacian supplies the extra
boundary condition in weak form. -/
open Tearing Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace Stagnation.Grow
local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {P k d l : ℝ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X]

def Realizes (D : Domain P k X) : Prop :=
  ∀ (U : X) (r : ℝ) (z : H10),
    (∀ W : X, ipk k z (D.disp W) = ((P*r : ℝ):ℂ)*⟪D.lap W,D.lap U⟫) →
    ∀ g : H10, (P:ℂ)*ipk k ((r:ℂ) • D.disp U) g = ⟪H1.toL2 (g:H1),H1.toL2 z⟫

theorem inviscid_realizes (hk : 0 < k) : Realizes (inviscid k) := by
  intro U r z e g
  have f : z = 0 := by
    have b := e (HH.mk 0 z)
    change ipk k (z:H1) z = _ at b
    rw [ipk_self,zero_mul,Complex.ofReal_zero,zero_mul,Complex.ofReal_eq_zero] at b
    by_contra h
    have a : 0 < ‖(z:H1)‖ := norm_pos_iff.mpr (by exact fun t => h (Subtype.ext t))
    have q := nk2_ge (k := k) (z:H1)
    rw [b] at q
    exact q.not_gt (mul_pos (lt_min one_pos (by positivity)) (by positivity))
  simp [f]

theorem viscous_realizes (hp : 0 < P) (hk : 0 < k) : Realizes (viscous hp k) := by
  intro U r z e g
  have t : H1.toL2 (z:H1) = ((P*r:ℝ):ℂ) • HV.Lx k U := by
    apply ext_inner_left ℂ
    intro f
    obtain ⟨W,-,rfl⟩ := HV.Lx_surj hk f
    rw [← HV.ipk_Lx,inner_smul_right]
    exact e W
  change (P:ℂ)*ipk k ((r:ℂ) • HH.x (HV.j U)) g = _
  rw [t,inner_smul_right,ipk_smul_left,← ipk_conj,HV.ipk_Lx,inner_conj_symm]
  push_cast; ring

theorem fieldMap_val (d : ℝ) (g : H10) : H1.toL2 (fieldMap d g) =
    ((1/d^3:ℝ):ℂ) • mulL G (H1.toL2 (g:H1)) := by
  rw [fieldMap_eq,map_smul,mulH_toL2]

namespace Domain
variable (D : Domain P k X) {U : X}

theorem mode_loss (hd : 0 < d) (U : X) :
    H1.toL2 (fieldMap d (HH.p2 (D.mode d l U)) -
      HH.p1 (((l/d^2:ℝ):ℂ) • D.mode d l U)) =
    (-((l/d^2:ℝ):ℂ)) • D.gap U := by
  rw [map_sub,fieldMap_val,map_smul,mode_flux,map_smul,← HH.x_eq,mode_vel,
    map_smul,map_smul,smul_smul,gap_eq,smul_sub]
  rw [show ((1/d^3:ℝ):ℂ)*((l*d:ℝ):ℂ) = ((l/d^2:ℝ):ℂ) by push_cast; field_simp]
  rw [neg_smul,neg_smul]; abel

theorem mode_drive (hk : 0 < k) (hd : 0 < d) (h : D.Kernel d l U) (W : X) :
    ipk k (lost k d (D.mode d l U) (((l/d^2:ℝ):ℂ) • D.mode d l U)) (D.disp W) =
    ((P*(l*d):ℝ):ℂ)*⟪D.lap W,D.lap U⟫ := by
  have q := D.disp_eqn h W
  have m : ipk k (drive k d (D.flux U) : H1) (D.disp W) =
      -Q k (D.flux U) (fieldMap d (HH.p2 (D.j W))) := drive_eq hk _ _ _
  rw [lost,Submodule.coe_sub,ipk_sub_left,mode_flux,m,D.flux_eqn h,fieldMap_val,
    inner_smul_left,Complex.conj_ofReal,← HH.x_eq,← HH.x_eq,map_smul,mode_vel,
    ipk_smul_left,ipk_smul_left]
  change -(-_ * (_ * ⟪mulL G (H1.toL2 (D.disp W)),D.gap U⟫)) -
    _ * (_ * ipk k (D.disp U) (D.disp W)) = _
  have nz := Complex.ofReal_ne_zero.mpr hd.ne'
  push_cast at q ⊢
  field_simp at q ⊢
  linear_combination -q

theorem eigen (hk : 0 < k) (hd : 0 < d) (r : Realizes D) (h : D.Kernel d l U) :
    Graph P k d (D.mode d l U) (((l/d^2:ℝ):ℂ) • D.mode d l U) := by
  constructor
  · intro a
    rw [mode_flux,D.flux_eqn h,D.mode_loss hd,inner_smul_right]
  intro g
  rw [mode_vel]
  exact r U (l*d) _ (D.mode_drive hk hd h) g

end Domain

structure Direction (P k d l C c : ℝ) (U : HH) : Prop where
  graph : Graph P k d U (((l/d^2:ℝ):ℂ) • U)
  size : N k d U ≤ C*d
  negative : c*d ≤ -E k U
  seed : ∀ hk : 0 < k, 1/2 ≤ ‖Q k (HH.p1 U) (H1.expE hk)‖

theorem directions_aux (hp : 0 ≤ P) (D : ∀ k : ℝ, Domain P k X)
    (reg : ∀ k, Regular (D k)) (recov : ∀ k, Recovery (D k))
    (eigen : ∀ k > 0, Realizes (D k)) {b : ℝ} (hb : 0 < b) :
    ∃ C ≥ 1, ∃ c > 0, ∃ a > 0, ∀ ε > 0,
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ k > 0, k/√d ≤ b →
        ∃ l ∈ Icc a 2, |l-root P (J*(k/√d)^2)| ≤ ε ∧ ∃ U, Direction P k d l C c U := by
  have hj := J_pos
  have z := root_spec hp (show 0 ≤ J*b^2 by positivity)
  let a := root P (J*b^2)/2
  have ha : 0 < a := half_pos z.1
  have h : a ≤ 1 := by unfold a; linarith [z.2.1]
  obtain ⟨C,hC,c,hc,δ,hδ,sz⟩ := vector_size ha (show a ≤ 2 by linarith)
  refine ⟨C,hC,c,hc,a,ha,fun ε he => ?_⟩
  have s : Continuous (fun d : ℝ => b*√d) := by fun_prop
  filter_upwards [frozen_law D hp reg recov b (lt_min he ha),Ioc_mem_nhdsGT hδ,
    mem_nhdsWithin_of_mem_nhds (s.continuousAt.eventually (gt_mem_nhds
      (show b*√(0:ℝ) < 1 by norm_num)))] with d q hd hd'
  intro k hk u
  have dp := hd.1
  have kl := ((div_le_iff₀ (Real.sqrt_pos.mpr dp)).mp u).trans hd'.le
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u 2) hj.le
  have t := (root_anti hp).antitoneOn (mem_Ici.mpr (by positivity : 0 ≤ J*(k/√d)^2))
    (mem_Ici.mpr (by positivity)) v
  obtain ⟨l,hl,r,U,hU,f,-⟩ := q k hk u
  have br := abs_le.mp (r.trans (min_le_right _ _))
  have l0 := (root_spec hp (show 0 ≤ J*(k/√d)^2 by positivity)).2.1
  have e : l ∈ Icc a 2 := by
    have b0 : 2*a = root P (J*b^2) := by unfold a; ring
    constructor <;> linarith
  obtain ⟨m,n,p⟩ := sz d hd l e hp hk kl _ U hU f
  exact ⟨l,e,r.trans (min_le_left _ _),_,(D k).eigen hk dp (eigen k hk) f,m,n,fun _ => p⟩

theorem directions (hp : 0 ≤ P) {b : ℝ} (hb : 0 < b) :
    ∃ C ≥ 1, ∃ c > 0, ∃ a > 0, ∀ ε > 0,
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ k > 0, k/√d ≤ b →
        ∃ l ∈ Icc a 2, |l-root P (J*(k/√d)^2)| ≤ ε ∧ ∃ U, Direction P k d l C c U := by
  rcases hp.eq_or_lt with h|h
  · subst P
    exact directions_aux le_rfl inviscid regular_inviscid inviscid_recovery
      (fun _ => inviscid_realizes) hb
  exact directions_aux hp (viscous h) (regular_viscous h) (viscous_recovery h)
    (fun _ => viscous_realizes h) hb

end Stagnation.Grow
