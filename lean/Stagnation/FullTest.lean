import Stagnation.LineForms

/-! Full-line test identities in the material coordinate at physical time. -/
open Tearing Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
open Stagnation.Comoving
noncomputable section
namespace Stagnation.Wave

local notation "⟪" x ", " y "⟫" => inner ℂ x y

def physicalLap (S k t : ℝ) (v u : H1R) :=
  (Real.exp (2*t):ℂ) * scaledIP (c S k (clock t)) v u

theorem lap_split (S k t : ℝ) (v u : H1R) : physicalLap S k t v u =
    2*(lapPair S k t (ev v) (ev u) + lapPair S k t (od v) (od u)) := by
  rw [physicalLap,ell_split,lapPair,lapPair]; ring

theorem weak_ell_split {v w : H1R} {b : ℝ} (h : ∀ u : H1R, ip0 u w = scaledIP b u v) :
    mass Even (ev w) = elliptic Even b (ev v) ∧ mass H10 (od w) = elliptic H10 b (od v) := by
  have e : ∀ a : Even, ∀ d : H10,
      ⟪a,mass Even (ev w)⟫ + ⟪d,mass H10 (od w)⟫ =
      ⟪a,elliptic Even b (ev v)⟫ + ⟪d,elliptic H10 b (od v)⟫ := by
    intro a d
    obtain ⟨u,hu⟩ := halves_bij.2 (a,d)
    have m := h u
    rw [mass_split,ell_split] at m
    simp only [ev,od,hu] at m
    rw [mass_form,mass_form]
    exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) m
  exact ⟨ext_inner_left ℂ fun a => by simpa using e a 0,
    ext_inner_left ℂ fun d => by simpa using e 0 d⟩

def firstBlock (u : H1R × H1R) : Even × H10 := (ev u.1,od u.2)
def secondBlock (u : H1R × H1R) : H10 × Even := (od u.1,ev u.2)

theorem blocks_eq (u : H1R × H1R) : blockPair u = (firstBlock u,secondBlock u) := rfl

variable {P S k t : ℝ}
def Material (P S k : ℝ) (z : Blocks) (y : ℝ → H1R × H1R) : Prop :=
  Differential Even H10 P S k z.1 (fun u => firstBlock (y u)) ∧
  Differential H10 Even P S k z.2 (fun u => secondBlock (y u))

def moving (y : ℝ → H1R × H1R) (t : ℝ) := y (clock t)

theorem block_cases (hs : 0 < S) (hk : 0 < k) {v : Initial S k} {U : ℝ → State}
    (h : BlockSolution P hs hk v U) :
    ∃ y : ℝ → H1R × H1R, Material P S k (toBlocks (κ_pos hs hk 0) v) y ∧
    (∀ t ≥ 0, U t = reconstruct hs hk t (blockPair (moving y t))) := by
  obtain ⟨z,a,b,e⟩ := h
  let y := fun t => blockPair.symm (z t)
  have m : ∀ t, (firstBlock (y t),secondBlock (y t)) = z t := fun t =>
    blockPair.apply_symm_apply (z t)
  have u : (fun s => firstBlock (y s)) = fun s => (z s).1 := funext fun s => congrArg Prod.fst (m s)
  have w : (fun s => secondBlock (y s)) = fun s => (z s).2 := funext fun s => congrArg Prod.snd (m s)
  refine ⟨y,?_,fun t ht => ?_⟩
  · rw [Material,u,w]; exact ⟨a,b⟩
  rw [e t ht,moving,blocks_eq,m]

variable {z : Blocks} {y : ℝ → H1R × H1R}

theorem Material.cont (h : Material P S k z y) : ContinuousOn (moving y) (Ici 0) := by
  have b : ContinuousOn (fun s => blockPair (y s)) (Ici 0) := h.1.2.1.prodMk h.2.2.1
  have a : ContinuousOn y (Ici 0) :=
    (blockPair.symm.continuous.comp_continuousOn b).congr fun t _ =>
      (blockPair.symm_apply_apply _).symm
  exact a.comp clock_cont.continuousOn clock_maps

theorem Material.flux (h : Material P S k z y) (hs : 0 < S) (hk : 0 < k)
    (φ : H1R) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ip0 φ (moving y s).1)
      (-physicalLap S k t φ (moving y t).1 +
        K k t * mag (clock t) φ (moving y t).2) (Ici 0) t := by
  have a := physical_flux le_top hs hk h.1 (ev φ) ht
  have b := physical_flux le_rfl hs hk h.2 (od φ) ht
  have e := (a.fun_add b).const_mul (2:ℂ)
  simp_rw [mass_split]
  refine e.congr_deriv ?_
  simp only [fluxRate,firstBlock,secondBlock,moving,lap_split,mag_split]
  ring

theorem Material.momentum (h : Material P S k z y) (hs : 0 < S) (hk : 0 < k)
    (φ : H1R) {ψ : ℝ → H1R} (cψ : Continuous ψ)
    (eq : ∀ s ≥ 0, ∀ u, ip0 u (ψ s) = scaledIP (c S k (clock s)) u φ)
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => physicalLap S k s φ (moving y s).2)
      (-(P:ℂ)*Real.exp (2*t)*physicalLap S k t (ψ t) (moving y t).2 -
        (K k t:ℂ)*Real.exp (2*t)*stress (c S k (clock t)) (clock t) φ (moving y t).1)
      (Ici 0) t := by
  have ce : Continuous (fun t => ev (ψ t)) := (halves.continuous.comp cψ).fst
  have co : Continuous (fun t => od (ψ t)) := (halves.continuous.comp cψ).snd
  have a := physical_vorticity hs hk h.1 (od φ) co
    (fun s h' => (weak_ell_split (eq s h')).2) ht
  have b := physical_vorticity hs hk h.2 (ev φ) ce
    (fun s h' => (weak_ell_split (eq s h')).1) ht
  have e := (b.fun_add a).const_mul (2:ℂ)
  simp_rw [lap_split]
  refine e.congr_deriv ?_
  simp only [vortRate,firstBlock,secondBlock,moving,stress_split]
  ring

end Stagnation.Wave
