"""Growth coefficients and finite differences for a Dawson sheet."""
import numpy as np
import scipy.sparse as sp
from scipy.special import dawsn, gamma
from scipy.optimize import brentq, minimize_scalar
from scipy.integrate import quad
from scipy.sparse.linalg import splu, eigs, LinearOperator

beta = np.sqrt(2)*brentq(lambda x: 2*x*dawsn(x)-1, .5, 1.5)
J = np.pi**1.5/4

def H(lam):
    u = lam**1.5
    return 4*(1-u)*gamma((5+u)/4)/(np.pi*lam**1.25*gamma((3+u)/4))

def rate(q):
    mu = J*q**2*(beta*q)**(1/3)
    return (beta*q)**(2/3)*brentq(lambda z: H(z)-mu, 1e-12, 1)

def integral(q):
    return quad(lambda t: rate(q*np.exp(-t)), 0, 1)[0]

def best(fun):
    r = minimize_scalar(lambda q: -fun(q), bounds=(.05,5), method='bounded',
                        options={'xatol':1.e-11})
    return float(r.x), float(-r.fun)

class Mesh:
    # y=(a,g) -> M y=(a,Lg) on a sinh mesh with a'(0)=g(0)=0.
    # At x=X both values vanish. Keep g(0) as a decoupled zero.
    def __init__(self,S,k0,n,X):
        self.S, self.k0 = S, k0
        d = (beta*k0*S**.5)**(-1/3)
        x = .6*d*np.sinh(np.linspace(0,np.arcsinh(X/(.6*d)),n+1))
        self.dx = r = np.diff(x)
        self.x = x = x[:-1]
        l = np.r_[r[0], r[:-1]]
        m, p = 2/(l*(l+r)), 2/(r*(l+r))
        def tri(a,b,c):
            return sp.diags([a[1:],b,c[:-1]],[-1,0,1],shape=(n,n),format="csc")
        self.I=I=sp.eye(n,format="csc")
        self.O=O=sp.diags(np.r_[0,np.ones(n-1)])
        self.Z=Z=I-O
        self.L=tri(-m,m+p,-p)-sp.csc_matrix(([m[0]],([0],[1])),shape=(n,n))
        self.D=tri(-x*r/(l*(l+r)),x*(r-l)/(l*r),x*l/(r*(l+r)))
        b=beta*np.sqrt(2)*dawsn(x/np.sqrt(2))
        bpp=-b-x*(beta-x*b)
        self.B=sp.diags(b)
        self.BM=self.B@self.L+sp.diags(bpp)
        self.OL=O@self.L+Z
        self.DL=self.D@self.OL
        self.DO=self.D@O
    def pair(self,t,flow=True):
        k=self.k0*np.exp(-t)
        K=k*np.sqrt(self.S)
        I=self.I
        M=sp.block_diag([I,self.OL+k*k*self.O],format='csc')
        A=sp.bmat([[int(flow)*self.D-self.L-k*k*I,K*self.B],
                   [-K*(self.BM+k*k*self.B),int(flow)*(self.DL+k*k*self.DO)]],
                  format='csc')
        return M,A
    def frozen(self,guess):
        M,A=self.pair(0,False)
        lu=splu(A-guess*M)
        op=LinearOperator(A.shape,lambda y: lu.solve(M@y),dtype=float)
        v0=np.r_[np.exp(-self.k0*self.x),np.zeros_like(self.x)]
        z=eigs(op,k=1,v0=v0,tol=1.e-9,return_eigenvectors=False)[0]
        assert abs(z.imag)<1.e-7*abs(z.real) and guess+1/z.real>0
        return guess+1/z.real
    def run(self,steps):
        n=len(self.x)
        a=np.exp(-self.k0*self.x)
        norm=lambda a: np.linalg.norm(a[:n]*np.sqrt(self.dx))
        z=np.r_[a/norm(a),np.zeros(n)]
        logamp=0.
        # midpoint freeze of A M^{-1}; [2/2] Pade via a conjugate pole pair.
        for j in range(steps):
            M,A=self.pair((j+.5)/steps)
            w=splu(M-A/((3+1j*np.sqrt(3))*steps)).solve(z)
            z=z-4*np.sqrt(3)*(M@w.imag)
            r=norm(z)
            logamp+=np.log(r)
            z/=r
        return logamp

if __name__=='__main__':
    import sys
    print('beta J',beta,J,'max instantaneous and integrated',best(rate),best(integral))
    print('quarter-power band limits',[(c,float(1.5*(1-np.exp(-2/3))*(beta*c)**(2/3))) for c in (1.,1.8)])
    if 'frozen' in sys.argv:
        q,g=best(rate)
        print('S, q, kappa, limiting coefficient, frozen / S^(2/7) (two grids)')
        for S in (1e6,1e8,1e10,1e14,1e18):
            k=q*S**(-1/14)
            print(S,q,k,g,*[Mesh(S,k,n,15/k).frozen(g*S**(2/7))/S**(2/7)
                             for n in (1200,2400)])
    if 'flow' in sys.argv:
        q,_=best(integral)
        for S in (1e6,1e8,1e10):
            for c in (1.,1.8,None):
                k=q*S**(-1/14) if c is None else c*S**(-1/8)
                scale=S**(2/7) if c is None else S**.25
                for m in (1,2):
                    n=360*m
                    steps=int(np.ceil(3*scale))*m
                    X=(12+4*m)/k
                    r=Mesh(S,k,n,X).run(steps)
                    print('flow',S,c,k,n,steps,X,r,r/scale,flush=True)
