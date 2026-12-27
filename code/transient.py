"""Short-time physical norm, kappa0=S^(-1/14), t_end=S^(-2/7)."""
import numpy as np
from scipy.sparse.linalg import splu, spsolve
from check import Mesh


def run(S,n,steps):
    k=S**(-1/14)
    T=S**(-2/7)
    m=Mesh(S,k,n,16/k)
    # Smooth plateau, cut off in 1 < k*x < 2.
    def f(z):
        return np.exp(-1/np.maximum(z,1.e-12))
    a=f(2-k*m.x)/(f(2-k*m.x)+f(k*m.x-1))
    z=np.r_[a,0*a]
    def physical(t,z):
        M,_=m.pair(t)
        ag=spsolve(M,z).reshape(2,-1)
        values=np.column_stack((ag, np.zeros(2)))
        sq=np.diff(values,axis=1)**2/m.dx
        sq+=.5*(k*np.exp(-t))**2*(values[:,1:]**2+ag**2)*m.dx
        return np.sqrt(sq.sum())
    init=peak=physical(0.,z)
    dt=T/steps
    for j in range(steps):
        M,A=m.pair((j+.5)*dt)
        w=splu(M-A*(dt/(3+1j*np.sqrt(3)))).solve(z)
        z-=4*np.sqrt(3)*(M@w.imag)
        if (j+1)%(steps//20)==0:
            peak=max(peak,physical((j+1)*dt,z))
    return peak/init/S**(5/28)

if __name__=='__main__':
    for S in (1e6,1e10,1e14,1e18):
        print(S,*[run(S,400*i,100*i) for i in (1,2)])
