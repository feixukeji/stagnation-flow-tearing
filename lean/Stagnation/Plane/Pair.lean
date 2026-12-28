import Stagnation.Plane.Tests

/-! Eliminate the tangential component of each wave in test pairings. -/
open Set Filter Topology MeasureTheory Tearing
open scoped ContDiff InnerProductSpace ComplexConjugate
open Stagnation.Wave
noncomputable section
namespace Stagnation.Cartesian
variable {φ ψ : ℝ → ℂ} {P S k t : ℝ} {v : Initial S k} {U : ℝ → State}

def dot (u : CField) (φ ψ : ℝ → ℂ) :=
  test (coord u 0) φ + test (coord u 1) ψ
def vt (b : ℝ) (φ ψ : ℝ → ℂ) (x : ℝ) := b * φ x - Complex.I*deriv ψ x
def bt (b : ℝ) (φ ψ : ℝ → ℂ) (x : ℝ) := Complex.I*b * φ x + deriv ψ x

theorem good_lin (p : Good φ) (q : Good ψ) (c d : ℂ) :
    Good (fun x => c*φ x + d*ψ x) :=
  ⟨(contDiff_const.mul p.1).add (contDiff_const.mul q.1),p.2.mul_left.add q.2.mul_left⟩

theorem good_vt (p : Good φ) (q : Good ψ) (b : ℝ) : Good (vt b φ ψ) := by
  unfold vt
  simpa only [sub_eq_add_neg,neg_mul] using good_lin p q.dd (b:ℂ) (-Complex.I)
theorem good_bt (p : Good φ) (q : Good ψ) (b : ℝ) : Good (bt b φ ψ) := by
  unfold bt
  simpa only [one_mul] using good_lin p q.dd (Complex.I*b) 1

theorem linear_test {u F : ℝ → ℂ} (m : MemLp u 2 volume) (p : Good φ) (q : Good ψ)
    (a b : ℂ) (e : ∀ x, F x = a*φ x + b*ψ x) :
    test u F = a*test u φ + b*test u ψ := by
  rw [test,test,test,← integral_const_mul,← integral_const_mul]
  erw [← integral_add ((m.integrable_mul p.mem).const_mul a) ((m.integrable_mul q.mem).const_mul b)]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Pi.mul_apply,e]; ring)

theorem scalar_test {u F : ℝ → ℂ} (a : ℂ) (e : ∀ x, F x = a*φ x) :
    test u F = a*test u φ := by
  rw [test,test,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [e]; ring)

theorem test_smul (u : LLn) (a : ℂ) (φ : ℝ → ℂ) :
    test (a • u : LLn) φ = a*test u φ := by
  rw [test,test,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul a u] with x h
  rw [h,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem test_plain (u : H1R) (p : Good φ) : test (H1R.toL u) φ = ip0 (probe p 0) u := by
  rw [← test_ip,show pulled 0 u = (H1R.toL u : ℝ → ℂ) by funext x; simp [pulled]]

theorem test_der (u : H1R) (p : Good φ) :
    test (H1R.d u) φ = -test (H1R.toL u) (deriv φ) := by
  have a := H1R.ibp_inner u (probe p 0)
  rw [probe_d,neg_zero,Real.exp_zero,Complex.ofReal_one,one_smul] at a
  have e : test (H1R.d u) φ = ⟪H1R.toL (probe p 0),H1R.d u⟫_ℂ := by
    rw [test,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [probe_val p 0] with x h
    simp [h,pull,RCLike.inner_apply]
  rw [e,test_plain u p.dd,ip0]
  exact eq_neg_of_add_eq_zero_right a

theorem dot_curl (u : H1R) (p : Good φ) (q : Good ψ) (b : ℝ) :
    dot (curl b u) φ ψ = test (H1R.toL u) (vt b φ ψ) := by
  rw [dot,curl_fst,curl_snd,test_smul,test_smul,test_der u q,
    linear_test (F := vt b φ ψ) (LLn.memLp _) p q.dd (b:ℂ) (-Complex.I) (by intro x; unfold vt; ring)]
  ring

theorem dot_mag (u : H1R) (p : Good φ) (q : Good ψ) (b : ℝ) :
    dot (curl b (Complex.I • u)) φ ψ = test (H1R.toL u) (bt b φ ψ) := by
  rw [dot_curl _ p q,map_smul,test_smul]
  symm
  exact scalar_test _ (fun x => by
    unfold vt bt
    linear_combination deriv ψ x * Complex.I_sq)

structure Mode (P S k : ℝ) (U : ℝ → State) : Prop where
  hs : 0 < S
  hk : 0 < k
  sol : ∃ v, Wave.Solves P S k v U

namespace Mode
variable (h : Mode P S k U)
include h

theorem values (ht : 0 ≤ t) : ∃ a₀ g₀ : H1R,
    (U t).fst = curl (κ S k t) g₀ ∧ (U t).snd = curl (κ S k t) (Complex.I • a₀) ∧
    a S k t (U t) =ᵐ[volume] H1R.toL a₀ ∧ g S k t (U t) =ᵐ[volume] H1R.toL g₀ := by
  obtain ⟨v,hv⟩ := h.sol
  let w := liftPair h.hs h.hk hv t
  have e := (liftPair_eq h.hs h.hk hv t ht).symm
  have e1 : (U t).fst = curl (κ S k t) w.2 := congrArg WithLp.fst e
  have e2 : (U t).snd = curl (κ S k t) (Complex.I • w.1) := congrArg WithLp.snd e
  have b := Complex.ofReal_ne_zero.mpr (κ_pos h.hs h.hk t).ne'
  refine ⟨w.1,w.2,e1,e2,?_,?_⟩
  · have z := coord_ae (U t).snd 0
    have l : coord (U t).snd 0 = (Complex.I * κ S k t) • H1R.toL w.1 := by
      rw [e2,curl_fst,map_smul,smul_smul,mul_comm]
    rw [l] at z
    filter_upwards [z,Lp.coeFn_smul (Complex.I*κ S k t) (H1R.toL w.1)] with x i j
    rw [a,← i,j,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ (mul_ne_zero Complex.I_ne_zero b)]
  have z := coord_ae (U t).fst 0
  have l : coord (U t).fst 0 = (κ S k t:ℂ) • H1R.toL w.2 := by rw [e1,curl_fst]
  rw [l] at z
  filter_upwards [z,Lp.coeFn_smul (κ S k t:ℂ) (H1R.toL w.2)] with x i j
  rw [g,← i,j,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ b]

theorem velocity (ht : 0 ≤ t) (p : Good φ) (q : Good ψ) :
    dot (U t).fst φ ψ = test (g S k t (U t)) (vt (κ S k t) φ ψ) := by
  obtain ⟨a₀,g₀,e,_,_,z⟩ := h.values ht
  rw [e,dot_curl _ p q,test_congr z]

theorem magnetic (ht : 0 ≤ t) (p : Good φ) (q : Good ψ) :
    dot (U t).snd φ ψ = test (a S k t (U t)) (bt (κ S k t) φ ψ) := by
  obtain ⟨a₀,g₀,_,e,z,_⟩ := h.values ht
  rw [e,dot_mag _ p q,test_congr z]

theorem mem (ht : 0 ≤ t) :
    MemLp (a S k t (U t)) 2 volume ∧ MemLp (g S k t (U t)) 2 volume := by
  obtain ⟨a₀,g₀,_,_,i,j⟩ := h.values ht
  exact ⟨(memLp_congr_ae i).mpr (LLn.memLp _),(memLp_congr_ae j).mpr (LLn.memLp _)⟩

theorem scalar_cont (p : Good φ) :
    ContinuousOn (fun t => test (a S k t (U t)) φ) (Ici 0) ∧
    ContinuousOn (fun t => test (g S k t (U t)) φ) (Ici 0) := by
  obtain ⟨v,hv⟩ := h.sol
  let w := liftPair h.hs h.hk hv
  have c := liftPair_cont h.hs h.hk hv
  have i := continuousOn_const (c := H1R.toL (probe p 0)) |>.inner (𝕜 := ℂ)
    (H1R.toL.continuous.comp_continuousOn c.fst)
  have j := continuousOn_const (c := H1R.toL (probe p 0)) |>.inner (𝕜 := ℂ)
    (H1R.toL.continuous.comp_continuousOn c.snd)
  constructor
  · apply i.congr
    intro t ht
    obtain ⟨a₀,g₀,e,f,z,_⟩ := h.values ht
    have u : Complex.I • a₀ = Complex.I • (w t).1 :=
      (curl_bij (κ_pos h.hs h.hk t)).1 (Subtype.ext
        (f.symm.trans (congrArg WithLp.snd (liftPair_eq h.hs h.hk hv t ht).symm)))
    dsimp only
    rw [test_congr z,smul_right_injective _ Complex.I_ne_zero u,test_plain _ p]; rfl
  apply j.congr
  intro t ht
  obtain ⟨a₀,g₀,e,_,_,z⟩ := h.values ht
  have u : g₀ = (w t).2 := (curl_bij (κ_pos h.hs h.hk t)).1 (Subtype.ext
    (e.symm.trans (congrArg WithLp.fst (liftPair_eq h.hs h.hk hv t ht).symm)))
  dsimp only
  rw [test_congr z,u,test_plain _ p]; rfl

end Mode
end Stagnation.Cartesian
