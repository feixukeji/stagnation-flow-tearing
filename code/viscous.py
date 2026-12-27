"""Independent finite differences for the inner functional and viscous outer ODE."""
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import spsolve
from scipy.optimize import brentq
from check import Mesh, H, J, beta, rate


def inner(lam, P, length, n):
    # Variables h=Phi-X, w=v-1. Free endpoint at x=length.
    # w(0)=-1 is eliminated. Differences for derivatives, trapezoids otherwise.
    dx=length/n
    x=np.linspace(0,length,n+1)
    wt=np.full(n+1,dx)
    wt[[0,-1]]*=.5
    D=sp.diags([-np.ones(n),np.ones(n)],[0,1],shape=(n,n+1))/dx
    D2=sp.diags([np.ones(n-1),-2*np.ones(n-1),np.ones(n-1)],
                [0,1,2],shape=(n-1,n+1))/dx**2
    R=dx*(D.T@D)
    L=sp.diags(lam*wt)
    M=sp.diags(-lam*x*wt)
    N=lam**2*R+P*lam*dx*(D2.T@D2)+sp.diags(lam*x**2*wt)
    A=sp.bmat([[R+L,M],[M,N]],format="csc")
    fixed=n+1
    active=np.arange(A.shape[0])!=fixed
    f=A[:,fixed].toarray().ravel()
    f[0]+=1
    u=spsolve(A[active,:][:,active],f[active])
    return f[active]@u-A[fixed,fixed]


class ViscousMesh(Mesh):
    def pair(self,t,flow=True):
        M,A=super().pair(t,flow)
        LD=self.OL+(self.k0*np.exp(-t))**2*self.O
        return M,A-sp.block_diag([0*self.I,LD@LD],format='csc')


if __name__=='__main__':
    q=.67525154
    mu=J*q*q*(beta*q)**(1/3)
    for P in (0,1):
        print('P',P,'q',q,'inviscid analytic limit',rate(q))
        for X,n in [(24,600),(48,2400),(96,9600)]:
            val=brentq(lambda l: inner(l,P,X,n)-mu,.15,.95,xtol=1e-8)
            print('X n lambda coeff',X,n,val,val*(beta*q)**(2/3))
    for S in (1e6,1e8,1e10,1e14):
        k=q*S**(-1/14)
        print('viscous frozen',S,*[ViscousMesh(S,k,n,15/k).frozen(
            val*(beta*q)**(2/3)*S**(2/7))/S**(2/7) for n in (800,1600)])
