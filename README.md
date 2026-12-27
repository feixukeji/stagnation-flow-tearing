# Tearing (plasmoid) instability of a stagnation-point current sheet

Xulei Sun, Yale University

[Paper](main.pdf) · [LaTeX source](main.tex) · [Growth curves](growth.pdf)

The Sonnerup–Priest sheet is an exact steady solution of incompressible resistive MHD. For its continuation to the plane, the logarithm of the largest linear gain at fixed time T is asymptotic to B_P(T) S^(2/7) in the combined velocity and magnetic L² norm. The coefficient maximizes the rate integrated along one stretching wave. At zero viscosity and T = 1 it is about 0.6365, at initial wavenumber about 1.0713 S^(3/7).

Theorem A gives the fixed-time law and the band with S^(1/4) growth. Theorem B gives the short-time peak gain and Section 9 derives threshold times. Theorem C concerns nonlinear escape and the safe initial radius for positive fixed magnetic Prandtl number. Its packets can be wide along the sheet.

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

The paper, its source and the figure are licensed under [CC BY 4.0](LICENSE-paper.md). The code, reference outputs and README use the [Apache License 2.0](LICENSE).
