# SCRIPT: HIDDEN-STATE-JOIN-01
# Superoperators as matrices on row-stacked vec; every rank read from singular values, scaled by time so |QLQ| is about 1.
import numpy as np
rng=np.random.default_rng(29)
def parts(H,tau,m,n):
    N=m*n;I=np.eye(N);L=-1j*(np.kron(H,I)-np.kron(I,H.T))
    R=np.zeros((m*m,N*N),complex);J=np.zeros((N*N,m*m),complex)
    for a in range(m):
        for b in range(m):
            for k in range(n):R[a*m+b,(a*n+k)*N+b*n+k]=1
            for k in range(n):
                for l in range(n):J[(a*n+k)*N+b*n+l,a*m+b]=tau[k,l]
    Q=np.eye(N*N)-J@R;return L,R,J,Q
def rk(M,t=1e-9):
    s=np.linalg.svd(M,compute_uv=False);return int((s>t*max(s[0],1e-300)).sum()) if s[0]>1e-12 else 0
def reach(D,X):     # orthonormal span of X, DX, DDX ...
    U,s,_=np.linalg.svd(X,full_matrices=False);B=U[:,s>1e-9*max(1,s[0])] if s[0]>1e-11 else U[:,:0];new=B
    while new.shape[1]:
        Y=D@new
        for _ in range(2):Y=Y-B@(B.conj().T@Y)
        U,s,_=np.linalg.svd(Y,full_matrices=False);new=U[:,s>1e-8];B=np.hstack([B,new])
    return B
def counts(H,tau,m,n):
    L,R,J,Q=parts(H,tau,m,n);s=np.linalg.norm(L,2) or 1;L=L/s;b=R@L@Q;d=Q@L@Q;c=Q@L@J
    W=reach(d,c);O=reach(d.conj().T,b.conj().T)      # written, and what the source can show
    return W.shape[1],O.shape[1],rk(O.conj().T@W,1e-8) if W.shape[1] and O.shape[1] else 0,b@c*s*s
herm=lambda N:(lambda A:(A+A.conj().T)/2)(rng.normal(size=(N,N))+1j*rng.normal(size=(N,N)))
P=[np.eye(2),np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]
def ham(kind,m,n):
    if kind=='generic':return herm(m*n)
    if kind=='uncoupled':return np.kron(herm(m),np.eye(n))+np.kron(np.eye(m),herm(n))
    if kind=='diagonal':return np.kron(np.diag(rng.integers(-2,3,m)),np.diag(rng.integers(-2,3,n))).astype(complex)
    if kind=='product':return np.kron(herm(m),herm(n))
    if kind=='sparse':
        A=np.zeros((m*n,m*n),complex)
        for _ in range(rng.integers(1,4)):
            i,j=rng.integers(0,m*n,2);z=rng.integers(1,3);A[i,j]+=z;A[j,i]+=z
        return A
    A=sum(rng.integers(-1,2)*np.kron(P[a],P[b]) for a in range(4) for b in range(4));return A.astype(complex)
def ref(kind,n):
    if kind=='mixed':return np.eye(n)/n
    if kind=='pure':t=np.zeros((n,n));t[0,0]=1;return t
    A=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n));A=A@A.conj().T+.3*np.eye(n)
    if kind=='faithful diag':A=np.diag(np.diag(A).real)
    return A/np.trace(A)
def coupling(H,m,n):    # part of H orthogonal to A x 1 + 1 x B
    T=H.reshape(m,n,m,n);A=np.einsum('akbk->ab',T);B=np.einsum('akal->kl',T);return H-np.kron(A,np.eye(n))/n-np.kron(np.eye(m),B)/m+np.trace(H)/(m*n)*np.eye(m*n)
from collections import Counter
if __name__=='__main__':
    for r in['mixed','faithful','faithful diag','pure']:
        C=Counter();gap=[]
        for t in range(240):
            kind=['generic','uncoupled','diagonal','product','sparse','pauli'][t%6];m,n=(2,2) if kind=='pauli' else[(2,2),(2,3),(3,2)][t//6%3]
            H=ham(kind,m,n);tau=ref(r,n);w,o,k,M0=counts(H,tau,m,n);cp=np.linalg.norm(coupling(H,m,n))>1e-9
            C['tests']+=1;C['kernel rank = source count']+=k==o;C['kernel rank < source']+=k<o
            z=np.linalg.norm(M0)<1e-9;C['first reading 0 iff no coupling']+=z==(not cp);C['coupled but whole kernel silent']+=cp and k==0;C['coupled']+=cp
            if r=='mixed':gap.append(abs(-np.trace(M0)-2*m*np.linalg.norm(coupling(H,m,n))**2/n))
        print(r,dict(C),'first-reading size formula gap %.1e'%max(gap) if gap else '')
