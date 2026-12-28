# Tearing (plasmoid) instability of a stagnation-point current sheet

Xulei Sun, Yale University · [xulei.sun@yale.edu](mailto:xulei.sun@yale.edu)  
Ruiyang Hu, Shanghai Jiao Tong University · [huruiyang@sjtu.edu.cn](mailto:huruiyang@sjtu.edu.cn)  
Kehan Wang, University of Science and Technology of China  
Yiyang Lu, The Chinese University of Hong Kong

[Paper, version 2](main.pdf) · [LaTeX source](main.tex) · [Lean proofs](lean/) · [Growth curves](growth.pdf)

The Sonnerup–Priest sheet is an exact steady solution of incompressible resistive MHD. For its continuation to the plane, the logarithm of the largest linear gain at fixed time T is asymptotic to B_P(T) S^(2/7) in the combined velocity and magnetic L² norm. The coefficient maximizes the rate integrated along one stretching wave. At zero viscosity and T = 1 it is about 0.6365, at initial wavenumber about 1.0713 S^(3/7).

Theorem A gives the fixed-time law and the band with S^(1/4) growth. Theorem B gives the short-time peak gain and Proposition 9.1 gives threshold times. Theorem C concerns nonlinear escape and the safe initial radius for positive fixed magnetic Prandtl number. Its packets can be wide along the sheet.

## Version 2

Version 1 contains the analytic proofs and numerical checks. Version 2 adds the Lean project and the correspondence in Section 12, Table 2. Section 3 proves uniqueness for plane weak solutions by convolution in coordinates moving with the flow. Sections 4–9 incorporate shorter estimates from the formalization. The statements of the theorems, lemmas and propositions are unchanged.

## Lean formalization

The [Lean project](lean/) uses Lean 4.37.1 and Mathlib v4.37.1. The [statement file](lean/Stagnation/Statement.lean) defines the three propositions below. The theorem [`_root_.linear`](lean/Stagnation/All/Linear.lean) proves their conjunction without additional hypotheses. The formalization covers the linear results. Section 10 gives the analytic proof of the nonlinear Theorem C. The numerical examples are separate from the formal proof.

| Paper | Lean statement | Proof |
| --- | --- | --- |
| Theorem A, fixed-time growth, optimal waves and (1.8) | `Stagnation.TheoremA` | `_root_.linear.1` |
| Theorem B, both ranges of peak gain in (1.9) | `Stagnation.TheoremB` | `_root_.linear.2.1` |
| Proposition 9.1, threshold times and the linear safety radius | `Stagnation.PropositionTimes` | `_root_.linear.2.2` |

The operator `Stagnation.linear` evolves real divergence-free velocity and magnetic fields on the plane. [`Stagnation.solves_iff_fourier` and `Stagnation.linear_evolves`](lean/Stagnation/Plane/Equivalence.lean) identify the Fourier construction with the unique solution of the [weak equations](lean/Stagnation/Equations.lean) for every P ≥ 0 and S > 0. [`Stagnation.M_exact`](lean/Stagnation/Cauchy.lean) gives the exact norm in (3.6).

The 103 modules in [`lean/Tearing/`](lean/Tearing/) are the transitive dependencies used from the [Lean formalization](https://github.com/feixukeji/tearing-mode-growth-rates/tree/20261226/lean) by Xulei Sun and Ruiyang Hu of [*The fastest tearing mode of a resistive current sheet*](https://doi.org/10.5281/zenodo.25643395). The [archived code](https://doi.org/10.5281/zenodo.25663060) includes the half-line Sobolev spaces and the inviscid layer calculation used here. The project collects the Mathlib imports in [one module](lean/MathlibImports.lean). All local source files are included.

### Build and audit

Install [elan](https://github.com/leanprover/elan) and run the following commands from the repository root. The first build needs network access for the pinned toolchain, dependencies and Mathlib cache.

```sh
cd lean
lake exe cache get
lake build
lake env lean Axioms.lean
```

[`Axioms.lean`](lean/Axioms.lean) prints the axiom dependencies of 109 selected declarations. It also checks every declaration in the local modules, including auxiliary and private declarations. The [audit](lean/axioms.txt) covered 8,863 declarations across 325 modules and found only `propext`, `Classical.choice` and `Quot.sound`. The check fails if it finds any other axiom.

## Reproduce the calculations

Run from the repository root with Python 3.11 or later, NumPy, SciPy and Matplotlib. The reference environment used Python 3.11.11, NumPy 2.3.5, SciPy 1.17.1 and Matplotlib 3.10.6.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -B code/check.py frozen
python -B code/check.py flow
python -B code/viscous.py
python -B code/transient.py
python -B code/figure.py
```

| Command | Output | Interpretation |
| --- | --- | --- |
| `check.py frozen` | [frozen.txt](reference_output/frozen.txt) | Maxima in Figure 1 and a shifted eigenvalue computation for a maintained static sheet on two grids |
| `check.py flow` | [flow.txt](reference_output/flow.txt) | Evolution to time one from exponential flux. The last two columns give the log gain of the flux L² norm and that gain divided by the predicted power of S. The entry None selects the optimal band. |
| `viscous.py` | [viscous.txt](reference_output/viscous.txt) | Discrete inner functional for P = 0 and 1, followed by the static viscous eigenvalue check at P = 1 |
| `transient.py` | [transient.txt](reference_output/transient.txt) | Table 1, sampled peak in the physical wave norm on two grids divided by S^(5/28) |
| `figure.py` | [growth.pdf](growth.pdf) | Regenerates Figure 1 from the analytic dispersion relation |

The flow diagnostic measures flux for one initial condition. The operator norm in the paper measures both physical fields. The checks use floating-point arithmetic and can vary in the last digits across libraries. None of the proofs requires the numerical outputs.

## Build the paper

With a current TeX Live installation, keep `growth.pdf` beside `main.tex` and run `pdflatex -halt-on-error main.tex` three times.

## Licenses

The paper, its source and the figure are licensed under [CC BY 4.0](LICENSE-paper.md). The Lean and Python code, reference outputs and README use the [Apache License 2.0](LICENSE).
