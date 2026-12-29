# SCRIPT: HIDDEN-STATE-JOIN-02
# Pure dephasing H = |0><0| x B0 + |1><1| x B1. The coherence sees frequencies (B0 level) - (B1 level),
# each with weight <a|b><b|tau|a>. A reference with <b|tau|a> = 0 hides one, although tau has no empty level.
# Exact rationals (fractions). b=(3/5,4/5): <b|tau|0>=3/5 t00+4/5 t10=0 -> t10=-3/4 t00.
from fractions import Fraction as F
import sympy as sp
b=sp.Matrix([sp.Rational(3,5),sp.Rational(4,5)]);B0=sp.diag(0,1);B1=3*b*b.T
def run(tau):
    m=n=2;H=sp.zeros(4);
    for k in range(2):
        for l in range(2):H[k,l]=B0[k,l];H[2+k,2+l]=B1[k,l]
    I=sp.eye(4);L=sp.kronecker_product(H,I)-sp.kronecker_product(I,H.T)   # rank ignores the factor -i
    R=sp.zeros(4,16);J=sp.zeros(16,4)
    for a in range(2):
        for c in range(2):
            for k in range(2):
                R[a*2+c,(a*2+k)*4+c*2+k]=1
                for l in range(2):J[(a*2+k)*4+c*2+l,a*2+c]=tau[k,l]
    Q=sp.eye(16)-J*R;d=Q*L*Q;b_=R*L*Q;c_=Q*L*J;M=[];x=c_
    for j in range(31):M.append(b_*x);x=d*x
    T=sp.Matrix(sp.BlockMatrix([[M[i+j] for j in range(16)] for i in range(16)]))
    O=[];y=b_
    for j in range(16):O.append(y);y=y*d
    return T.rank(),sp.Matrix.vstack(*O).rank()
t=sp.Rational(1,2);skew=sp.Matrix([[t,-t*sp.Rational(3,4)],[-t*sp.Rational(3,4),1-t]])
print('skew reference eigenvalues',list(skew.eigenvals()),'overlap',(b.T*skew)[0])
for name,tau in[('mixed',sp.eye(2)/2),('skew, no empty level',skew),('generic, no empty level',sp.Matrix([[sp.Rational(2,3),sp.Rational(1,7)],[sp.Rational(1,7),sp.Rational(1,3)]]))]:print(name,'kernel rank, source count =',run(tau))
# Hermiticity of H is needed: H = E01 x E01, evenly mixed reference.
def run_h(H,tau):
    global B0,B1
    I=sp.eye(4);L=sp.kronecker_product(H,I)-sp.kronecker_product(I,H.T);R=sp.zeros(4,16);J=sp.zeros(16,4)
    for a in range(2):
        for c in range(2):
            for k in range(2):
                R[a*2+c,(a*2+k)*4+c*2+k]=1
                for l in range(2):J[(a*2+k)*4+c*2+l,a*2+c]=tau[k,l]
    Q=sp.eye(16)-J*R;d=Q*L*Q;x=Q*L*J;y=R*L*Q;M=[];O=[]
    for j in range(31):M.append(R*L*Q*x);x=d*x
    for j in range(16):O.append(y);y=y*d
    return sp.Matrix(sp.BlockMatrix([[M[i+j] for j in range(16)] for i in range(16)])).rank(),sp.Matrix.vstack(*O).rank()
E1=sp.zeros(2);E1[0,1]=1
print('not Hermitian, mixed kernel rank, source count =',run_h(sp.kronecker_product(E1,E1),sp.eye(2)/2))
