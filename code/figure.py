"""Plot the two functions optimized in the inviscid problem."""
from pathlib import Path
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from check import rate, integral, best

mpl.rcParams.update({"font.size": 10, "mathtext.fontset": "stix",
                     "font.family": "DejaVu Sans", "pdf.fonttype": 42})
fig, ax = plt.subplots(figsize=(6.3, 3.25))
fig.subplots_adjust(left=.112, right=.974, bottom=.175, top=.94)
q = np.geomspace(.05, 10, 350)
for fun, label, color, linestyle, offset, alignment in (
        (rate, r"$f_0(q)$   Instantaneous rate", "#155c84", "-", (-16, 8), "right"),
        (integral, r"$I_0(q,1)$   Integrated rate", "#b24b24", "--", (18, 9), "left")):
    ax.plot(q, [fun(x) for x in q], linestyle=linestyle, color=color, label=label, lw=2)
    x, y = best(fun)
    ax.plot(x, y, 'o', color=color, ms=5)
    ax.annotate(f"({x:.4f}, {y:.4f})", (x, y), xytext=offset,
                textcoords="offset points", ha=alignment, color=color, fontsize=9,
                arrowprops=dict(arrowstyle="-", lw=.8, color=color))
ax.set_xscale("log")
ticks = [.05, .1, .2, .5, 1, 2, 5, 10]
ax.set_xticks(ticks, [str(t) for t in ticks])
ax.set(xlim=(.05, 10), ylim=(0, .76), xlabel=r"Initial wavenumber $q=K_0/S^{3/7}$",
       ylabel=r"Coefficient of $S^{2/7}$")
ax.spines[['top', 'right']].set_visible(False)
ax.grid(axis='y', color="#dfe5e9", lw=.6)
ax.legend(loc="lower center", bbox_to_anchor=(.49, .012), frameon=False, fontsize=9)
fig.savefig(Path(__file__).resolve().parents[1] / "growth.pdf",
            metadata={"CreationDate": None, "ModDate": None})
