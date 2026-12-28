import Stagnation.Trajectory
import Stagnation.Clock
import Tearing.WL2

/-! Full-line weak forms in material space, split into the orthogonal
parity sectors. The signs in the force use odd B and even B'. -/
open Tearing MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

local notation "⟪" x ", " y "⟫" => inner ℂ x y

def ip0 (v u : H1R) := ⟪H1R.toL v,H1R.toL u⟫
def ip1 (v u : H1R) := ⟪H1R.d v,H1R.d u⟫
def scaledIP (b : ℝ) (v u : H1R) := ip1 v u + (b:ℂ)*ip0 v u

def mag (s : ℝ) (v u : H1R) := ⟪H1R.toL v,mulR (B s) (H1R.toL u)⟫
def stress (b s : ℝ) (v u : H1R) :=
  ⟪H1R.d v, mulR (B s) (H1R.d u)⟫ -
    ⟪H1R.d v,mulR (Bx s) (H1R.toL u)⟫ + (b:ℂ)*mag s v u

theorem B_neg (s x : ℝ) : B s (-x) = -B s x := by rw [B,B,F,F,mul_neg,G_odd,mul_neg]
theorem Bx_neg (s x : ℝ) : Bx s (-x) = Bx s x := by
  rw [Bx_eq,Bx_eq,dG_eq,dG_eq,mul_neg,G_odd,neg_mul_neg]

theorem bdd_line {f : ℝ → ℝ} (hf : BddM f) (cf : Continuous f) (e : ∀ x, |f (-x)| = |f x|) :
    BddR f := by
  obtain ⟨C,h⟩ := hf.bdd
  refine ⟨cf.aestronglyMeasurable,max C |f 0|,fun x => ?_⟩
  rcases lt_trichotomy x 0 with a|rfl|a
  · rw [← e x]; exact (h _ (neg_pos.mpr a)).trans (le_max_left _ _)
  · exact le_max_right _ _
  exact (h _ a).trans (le_max_left _ _)

theorem B_bdd (s : ℝ) : BddR (B s) := bdd_line (B_C1 s).bm (B_C1 s).cont
  (fun x => by rw [B_neg,abs_neg])
theorem Bx_bdd (s : ℝ) : BddR (Bx s) := bdd_line (B_C1 s).bm' (B_C1 s).cont'
  (fun x => by rw [Bx_neg])

theorem res_field_plus (s : ℝ) (u : LLn) : resP (mulR (B s) u) = field s (resP u) := by
  rw [← B_field]; exact resP_mulR (B_bdd _) (B_C1 s).bm (fun _ _ => rfl) u
theorem res_field_minus (s : ℝ) (u : LLn) : resM (mulR (B s) u) = -field s (resM u) := by
  rw [← B_field]
  apply Lp.ext
  filter_upwards [resM_ae (mulR (B s) u),ae_restrict_of_ae (ae_neg (mulR_ae (B_bdd s) u)),
    Lp.coeFn_neg (mulL (B s) (resM u)),mulL_ae (B_C1 s).bm (resM u),resM_ae u]
    with x a b c d e
  rw [a,b,c,Pi.neg_apply,d,e,B_neg,Complex.ofReal_neg,neg_mul]
theorem res_slope_plus (s : ℝ) (u : LLn) : resP (mulR (Bx s) u) = slope s (resP u) := by
  rw [← B_slope]; exact resP_mulR (Bx_bdd _) (B_C1 s).bm' (fun _ _ => rfl) u
theorem res_slope_minus (s : ℝ) (u : LLn) : resM (mulR (Bx s) u) = slope s (resM u) := by
  rw [← B_slope]; exact resM_mulR (Bx_bdd _) (B_C1 s).bm' (fun x _ => Bx_neg s x) u

abbrev ev (u : H1R) : Even := (halves u).1
abbrev od (u : H1R) : H10 := (halves u).2

theorem val_p (u : H1R) : resP (H1R.toL u) = val Even (ev u) + val H10 (od u) := by
  rw [← H1R.toL2_RP,← halves_left,map_add]; rfl
theorem val_m (u : H1R) : resM (H1R.toL u) = val Even (ev u) - val H10 (od u) := by
  rw [← H1R.toL2_RM,← halves_right,map_sub]; rfl
theorem dx_p (u : H1R) : resP (H1R.d u) = dx Even (ev u) + dx H10 (od u) := by
  rw [← H1R.d_RP,← halves_left,map_add]; rfl
theorem dx_m (u : H1R) : resM (H1R.d u) = -(dx Even (ev u) - dx H10 (od u)) := by
  apply neg_injective; rw [neg_neg,← H1R.d_RM,← halves_right,map_sub]; rfl

theorem mass_split (v u : H1R) :
    ip0 v u = 2*(⟪val Even (ev v),val Even (ev u)⟫ + ⟪val H10 (od v),val H10 (od u)⟫) := by
  rw [ip0,LLn.inner_eq,val_p,val_p,val_m,val_m]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]; ring

theorem ell_split (b : ℝ) (v u : H1R) :
    scaledIP b v u = 2*(⟪ev v,elliptic Even b (ev u)⟫ + ⟪od v,elliptic H10 b (od u)⟫) := by
  rw [scaledIP,ip1,LLn.inner_eq,dx_p,dx_p,dx_m,dx_m,mass_split,
    elliptic_form,elliptic_form]
  simp only [inner_neg_neg,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]; ring

theorem mag_split (s : ℝ) (v u : H1R) :
    mag s v u = 2*(⟪val Even (ev v),field s (val H10 (od u))⟫ +
      ⟪val H10 (od v),field s (val Even (ev u))⟫) := by
  rw [mag,LLn.inner_eq,res_field_plus,res_field_minus,val_p,val_p,val_m,val_m]
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_neg_right,
    inner_sub_left,inner_sub_right]; ring

theorem stress_split (S k s : ℝ) (v u : H1R) :
    stress (c S k s) s v u =
      2*(⟪od v,Comoving.force Even H10 S k s (ev u)⟫ +
        ⟪ev v,Comoving.force H10 Even S k s (od u)⟫) := by
  rw [stress,LLn.inner_eq,LLn.inner_eq,res_field_plus,res_field_minus,
    res_slope_plus,res_slope_minus,dx_p,dx_p,dx_m,dx_m,val_p,val_m,
    mag_split,force_form,force_form]
  simp only [map_add,map_sub,map_neg,inner_add_left,inner_add_right,inner_neg_right,inner_neg_left,
    inner_sub_left,inner_sub_right]; ring

end Stagnation.Wave
