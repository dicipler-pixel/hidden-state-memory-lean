# SCRIPT: HIDDEN-STATE-BOUND-01
# The kernel count of any reference is at most the intrinsic count, and the evenly mixed one reaches it.
# Exact arithmetic modulo a large prime p with a square root of -1; a rank mod p can only undercount.
import random
p=2147483629
while pow(2,p-1,p)!=1 or p%4!=1:p-=2
def isp(q):
    if any(q%s==0 for s in range(3,1000,2)):return False
    d,r=q-1,0
    while d%2==0:d//=2;r+=1
    for a in(2,3,5,7):
        x=pow(a,d,q)
        if x in(1,q-1):continue
        for _ in range(r-1):
            x=x*x%q
            if x==q-1:break
        else:return False
    return True
while not(isp(p) and p%4==1):p-=2
i=next(x for x in(pow(a,(p-1)//4,p) for a in range(2,50)) if x*x%p==p-1)
import numpy as np
def mul(A,B):
    A=A%p;B=B%p;lo=A&0xffff;hi=A>>16
    return ((((hi[:,:,None]*B[None,:,:])%p).sum(1)%p*65536)%p+((lo[:,:,None]*B[None,:,:])%p).sum(1)%p)%p
def rank(M):
    M=M.copy()%p;r=0
    for c in range(M.shape[1]):
        w=np.nonzero(M[r:,c])[0]
        if len(w)==0:continue
        k=r+w[0];M[[r,k]]=M[[k,r]];M[r]=M[r]*pow(int(M[r,c]),p-2,p)%p
        o=np.nonzero(M[:,c])[0];o=o[o!=r];M[o]=(M[o]-M[o,c][:,None]*M[r][None,:]%p)%p;r+=1
        if r==M.shape[0]:break
    return r
def sup(H,tau,m,n):
    N=m*n;I=np.eye(N,dtype=np.int64);L=(np.kron(H,I)-np.kron(I,H.T))%p
    R=np.zeros((m*m,N*N),np.int64);J=np.zeros((N*N,m*m),np.int64)
    for a in range(m):
        for b in range(m):
            for k in range(n):
                R[a*m+b,(a*n+k)*N+b*n+k]=1
                for l in range(n):J[(a*n+k)*N+b*n+l,a*m+b]=tau[k,l]
    return L,R,J,(np.eye(N*N,dtype=np.int64)-mul(J,R))%p
def krylov(d,x,k):
    out=[x]
    for _ in range(k):out.append(mul(d,out[-1]))
    return out
def test(H,tau,m,n):
    L,R,J,Q=sup(H,tau,m,n);D=(m*n)**2;K=D
    d=mul(Q,mul(L,Q));W=np.hstack(krylov(d,mul(Q,mul(L,J)),K));O=np.hstack(krylov(d.T,mul(R,mul(L,Q)).T,K)).T
    seen=np.hstack(krylov(L.T,R.T,K+1)).T
    return rank(mul(O,W)),rank(seen)-m*m
def herm(N,rng,sp):
    A=np.zeros((N,N),np.int64)
    for a in range(N):
        for b in range(a,N):
            if rng.random()<sp:
                x,y=rng.randint(-3,3),rng.randint(-3,3)*(a!=b);A[a,b]=(x+i*y)%p;A[b,a]=(x-i*y)%p
    return A
if __name__=='__main__':
    rng=random.Random(5);c=dict(mixed_equal=0,mixed=0,any_below=0,any_strict=0,any=0)
    for t in range(60):
        m,n=[(2,2),(2,3),(3,2)][t%3];H=herm(m*n,rng,[.25,.5,1][t//3%3]);inv=pow(n,p-2,p)
        k,s=test(H,np.eye(n,dtype=np.int64)*inv%p,m,n);c['mixed']+=1;c['mixed_equal']+=k==s
        T=np.array([[rng.randint(-3,3) for _ in range(n)] for _ in range(n)],dtype=np.int64);T[0,0]+=1-np.trace(T)
        if t%4==0:T=np.zeros((n,n),np.int64);T[0,0]=1
        G=H if t%2 else np.array([[rng.randint(-2,2)*(rng.random()<.5) for _ in range(m*n)] for _ in range(m*n)],dtype=np.int64)
        k,s=test(G%p,T%p,m,n);c['any']+=1;c['any_below']+=k<=s;c['any_strict']+=k<s
    print(c);assert c['mixed_equal']==c['mixed'] and c['any_below']==c['any']
    # the reference that shows 4 of 6 (undercount_check.py), mixed with a little of the evenly mixed one
    q=lambda a,b:a*pow(b,p-2,p)%p
    H=np.zeros((4,4),np.int64);H[1,1]=1;H[2,2],H[2,3],H[3,2],H[3,3]=q(27,25),q(36,25),q(36,25),q(48,25)
    T=np.array([[q(1,2),-q(3,8)%p],[-q(3,8)%p,q(1,2)]],dtype=np.int64);M=np.eye(2,dtype=np.int64)*q(1,2)
    out=[test(H,(M*q(8-k,8)+T*q(k,8))%p,2,2) for k in range(9)];print('8 = all skew:',out)
    assert out[8]==(4,6) and all(o==(6,6) for o in out[:8])
