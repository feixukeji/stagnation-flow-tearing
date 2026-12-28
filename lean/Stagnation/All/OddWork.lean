import Stagnation.All.OddSize

/-! In the physical energy identity the slope factors are localized.
Odd flux vanishes at the origin; the other trace costs only k^(-1/2). -/
open Set Filter Topology MeasureTheory Tearing
open Stagnation.Comoving
open scoped InnerProductSpace
noncomputable section
namespace Stagnation.All
variable {P S K T s t u : ℝ}

def plain : Correction where
  op := fun _ => 0
  dot := fun _ => 0
  cont := continuous_const
  dcont := continuous_const
  der := fun _ _ => hasDerivAt_const _ _
  sym := by simp

theorem plain_eq (S K s : ℝ) (x : Other) : energy plain S K s x = total S K s x := by
  simp [energy,plain,total,corrected,quad]

def velocityCost (s : ℝ) (g : Wave.Even) :=
  10*β*‖weight (val Wave.Even g)‖ + 20*β*‖dx Wave.Even g‖

theorem plain_rate (hk : 0 < K) (S s : ℝ) (x : Other) :
    bill plain S K s x 0 ≤ 4*total S K s x + 2*K*‖dx H10 x.1‖*velocityCost s x.2 := by
  have p := β_pos
  have h := r_pos s
  have a : val H10 (flux H10 Wave.Even s x.2) = field s (val Wave.Even x.2) := by
    change H1.toL2 (flux H10 Wave.Even s x.2 : H1) = _
    rw [flux_eq le_rfl,mulH_toL2,B_field]; rfl
  have l : (⟪pot s (val H10 x.1),field s (val Wave.Even x.2)⟫_ℂ).re ≤
      ‖dx H10 x.1‖*velocityCost s x.2 := by
    rw [← cross_eq (Or.inl (le_refl H10) : Opposite H10 Wave.Even)]
    have b := (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ)
      (dx H10 x.1) (slope s (val Wave.Even x.2))).trans
      (mul_le_mul_of_nonneg_left (slope_weight s _) (norm_nonneg _)))
    have c := (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ)
      (dx Wave.Even x.2) (slope s (val H10 x.1))).trans
      (mul_le_mul_of_nonneg_left ((slope_weight s _).trans
        (mul_le_mul_of_nonneg_left (hardy_zero x.1) (by positivity))) (norm_nonneg _)))
    unfold velocityCost
    linarith only [b,c]
  have j := (mul_le_mul_of_nonneg_left l (show 0 ≤ coupling K s by unfold coupling; positivity)).trans
    (mul_le_mul_of_nonneg_right (coupling_le hk s) (by unfold velocityCost; positivity))
  have z : cost plain (c S K s) s x.1 0 = 0 := by simp [cost,plain,form]
  rw [bill,z,show plain.op s = 0 by rfl,sub_zero,a,total]
  linarith only [j,en_nonneg (show 0 ≤ c S K s from sq_nonneg _) x.1]

def vc (T : ℝ) := β^2*(400*Real.exp T^2 + 1600*cutoff T)

theorem vc_pos (T : ℝ) : 0 < vc T := by have := β_pos; unfold vc cutoff; positivity

theorem velocity_cost (hs : 0 < S) (hk : 0 < K) (k : sheet S K ≤ cutoff T)
    (e : s ∈ Icc 0 (clock T)) (g : Wave.Even) :
    sheet S K * velocityCost s g ^ 2 ≤ vc T * en (c S K s) g := by
  have p := sheet_pos hs hk
  have cp := (c_pos hs hk s).le
  have r' := r_pos s
  have b := sup_sq g (mul_pos p (pow_pos r' 2)) (le_refl 0)
  change sheet S K*r s^2 * ‖H1.f g 0‖^2 ≤ en ((sheet S K*r s^2)^2) g at b
  rw [← c_sheet] at b
  have f : sheet S K * ‖H1.f g 0‖^2 ≤ Real.exp T^2 * en (c S K s) g := by
    have i := pow_le_pow_left₀ zero_le_one (r_floor e) 2
    linarith only [mul_le_mul_of_nonneg_right i (show 0 ≤ sheet S K * ‖H1.f g 0‖^2 by positivity),
      mul_le_mul_of_nonneg_left b (sq_nonneg (Real.exp T))]
  have i : sheet S K * ‖dx Wave.Even g‖^2 ≤ cutoff T * en (c S K s) g :=
    mul_le_mul k (le_add_of_nonneg_right (mul_nonneg cp (sq_nonneg _)))
      (sq_nonneg _) (p.le.trans k)
  have h : ‖weight (val Wave.Even g)‖^2 ≤ 2*‖H1.f g 0‖^2 + 4*‖dx Wave.Even g‖^2 := hardy g
  have j : sheet S K * ‖weight (val Wave.Even g)‖^2 ≤
      (2*Real.exp T^2 + 4*cutoff T)*en (c S K s) g := by
    linarith only [f,i,mul_le_mul_of_nonneg_left h p.le]
  unfold velocityCost vc
  linarith only [mul_le_mul_of_nonneg_left j (sq_nonneg β),
    mul_le_mul_of_nonneg_left i (sq_nonneg β),
    mul_nonneg p.le (sq_nonneg (10*β*‖weight (val Wave.Even g)‖ - 20*β*‖dx Wave.Even g‖))]

theorem plain_young (hk : 0 < K) (S s : ℝ) (hu : 0 < u) (x : Other) :
    bill plain S K s x 0 ≤ (4+1/u) * total S K s x + u*K^2*velocityCost s x.2^2 := by
  have i : ‖dx H10 x.1‖^2 ≤ total S K s x :=
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (le_add_of_nonneg_right (en_nonneg (sq_nonneg _) _))
  refine (plain_rate hk S s x).trans ?_
  apply le_of_mul_le_mul_left _ hu
  have e : u*(4+1/u) = 4*u+1 := by field_simp
  linarith only [congrArg (· * total S K s x) e,i,
    sq_nonneg (‖dx H10 x.1‖-u*K*velocityCost s x.2)]

theorem odd_plain (hp : 0 ≤ P) (hs : 0 < S) (hk : 0 < K) (k : sheet S K ≤ cutoff T)
    {x : Other} {y : ℝ → Other} (d : Differential H10 Wave.Even P S K x y)
    (hu : u ∈ Ioc 0 (clock T)) :
    total S K u (y u) ≤ (1 + (u*K)^2/sheet S K * (vc T*oddCap T)) *
      total S K 0 x * Real.exp (4*clock T+1) := by
  obtain ⟨v,cv,dv,ev⟩ := extend_solution d
  have up := hu.1
  have p := sheet_pos hs hk
  have a := vc_pos T
  have b := oddCap_pos T
  have n := total_nn S K 0 x
  let F := (u*K)^2/sheet S K * (vc T*oddCap T)*total S K 0 x
  have fn : 0 ≤ F := by unfold F; positivity
  let g := fun s => total S K s (v s)+F
  have cg : Continuous g := (total_cont S K cv).add continuous_const
  have coef : 0 ≤ 4+1/u := by positivity
  have h : ∀ s ∈ Icc 0 u, bill plain S K s (v s) 0 ≤ (4+1/u)*g s := by
    intro s e
    have et : s ∈ Icc 0 (clock T) := ⟨e.1,e.2.trans hu.2⟩
    obtain ⟨l,r⟩ := odd_control hp hs hk dv et
    have j : en (c S K s) (v s).2 ≤ oddCap T*total S K 0 x :=
      (le_add_of_nonneg_left (mul_nonneg (c_pos hs hk s).le (sq_nonneg _))).trans (l.trans r)
    have f := (velocity_cost hs hk k et (v s).2).trans (mul_le_mul_of_nonneg_left j a.le)
    have i : u*K^2*velocityCost s (v s).2^2 ≤ 1/u*F := by
      unfold F
      field_simp
      linarith only [f]
    refine (plain_young hk S s up (v s)).trans ?_
    unfold g; linarith only [fn,i]
  have q := bounded_gronwall cg coef (fun t ht => by
    have l := energy_integral plain le_rfl (Or.inl le_rfl) hp hs hk dv cv
      (continuous_const (y := (0:H10))) (continuous_const.mul cg) ht.1
      (fun s e => h s ⟨e.1,e.2.trans ht.2⟩)
    rw [plain_eq,plain_eq] at l
    unfold g at *
    simpa using l) up.le
  have e : (4+1/u)*u ≤ 4*clock T+1 := by
    rw [add_mul,one_div,inv_mul_cancel₀ up.ne']
    linarith [hu.2]
  have z : g 0 = (1 + (u*K)^2/sheet S K * (vc T*oddCap T))*total S K 0 x := by
    unfold g F; rw [dv.1]; ring
  rw [← ev u up.le,← z]
  exact (le_add_of_nonneg_right fn).trans (q.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr e) (add_nonneg (total_nn _ _ _ _) fn)))

end Stagnation.All
