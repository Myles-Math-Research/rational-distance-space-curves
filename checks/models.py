"""Exact checks for both distance models and the normal-form calculation."""
from math import gcd
import sympy as S

x, y, u, z, a, b, c, h = S.symbols("x y u z a b c h")
def eq(left, right=0):
    assert S.cancel(left-right) == 0, (left, right)

def matrix(p,n):
    q = S.Poly(p,x,y)
    assert q.degree(x)==q.degree(y)==n
    return S.Matrix(n+1,n+1,lambda i,j:q.nth(i,j))

def verify(tag, numbers, d, n, H, k, degree):
    # Recompute directly from coordinates, without polarizing the norm identity.
    p = S.Matrix(numbers)/d
    delta = p - p.subs(x,y)
    # k here is the numerator multiplier for the SQUARED distance after
    # cancelling one denominator from each side.
    eq(delta.dot(delta), k*(x-y)**2*H**2/(d*d.subs(x,y)))
    eq(p.dot(p), n/d)
    assert S.gcd_list([d,*numbers])==1 and S.gcd(d,n)==1
    ds = [S.degree(v,x) for v in [d,*numbers,n]]
    assert max(ds[:4]) == degree and ds[-1]==degree+1 and gcd(degree,degree+1)==1
    A = S.Matrix([[S.expand(v).coeff(x,j) for j in range(degree+2)] for v in [d,*numbers,n]])
    assert A.rank()==5
    K = (x-y)*H
    M = matrix(K**2,degree+1)
    B = matrix(K,(degree+1)//2)
    assert B.det()!=0 and M.rank()==5
    assert k*M == A.T*S.Matrix([[0,0,0,0,1],[0,-2,0,0,0],[0,0,-2,0,0],
                      [0,0,0,-2,0],[1,0,0,0,0]])*A
    print(tag, 'degrees',ds,'lift rank',A.rank(),'det(half)',B.det())
    print(' squared speed', S.factor(p.diff(x).dot(p.diff(x))))
    print(' det at 0,1,2,3',S.factor(S.Matrix.hstack(*[p.subs(x,i)-p.subs(x,0) for i in (1,2,3)]).det()))
    return p

U, V = 18*x-2*x**9, 12*x**3*(3-x**4)
H = (x**2+4*x*y+y**2)**2+(3+x**2*y**2)**2
P = verify('nonic',[9*x-54*x**5+x**9,U+V,U-V],9*(1+x**4)**2,x**2*(x**4+9)**2,H,9,9)
assert P.subs(x,1)==S.Matrix([-11,10,-2])/9
G=x**2*y**2+x**2+8*x*y+y**2+25
Q = verify('quintic',[10*(x**4-10*x**2+5),4*x*(x**4-25),x*(3*x**4-50*x**2+75)],
           25*(1+x**2)**2,x**6-10*x**4+25*x**2+100,G,25,5)
C=(1-5*u**2)/(1+5*u**2)
T=2*u/(1+5*u**2)
F=4*C**2+1
q47=S.Matrix([2*(16*C**4-12*C**2+1),4*C*(2*C**2-1)/T,C*(16*C**4-16*C**2+3)/T])/F**2
for r in q47-Q.subs(x,C/T):
    eq(r)
assert S.degree(S.numer(S.cancel(C/T)),u)==2
print('Qiu (46)-(47) after v=c/s: exact, parameter degree 2')
# Both bounds on the pencil degree are sharp. Suppress the constant multipliers.
w=S.Symbol('w')
q0,q1=-(y+5*S.I),24*y-40*S.I
for point,value in [(0,q0),(5*S.I,q1)]:
    eq(((x-y)*G).subs(x,point),y*(y-5*S.I)*value)
assert S.resultant(q0,q1,y)!=0
u0,u1,u2=-(y**2+w**2),8*(y**2-2*w*y-w**2),8*(y**2+2*w*y-w**2)
for point,value in [(0,u0),(w,u1),(-w,u2)]:
    rem=S.rem(((x-y)*H).subs(x,point)-y*(y**2-w**2)*value,w**4+9,w)
    eq(rem)
eq(u1**2+u2**2,128*u0**2)
assert S.gcd(S.resultant(u0,u1,y),w**4+9)==1
assert S.degree(q1**2,y)==2 and S.degree(u1**2,y)==4
print('pencil degrees 2 and 4, independent marks 0 and 128 on the nonic')
# Comparing older auxiliary maps and polynomials.
j=S.sqrt(-3)
p=j*x**2-1
q=x*(x**2-j)
R=x**2+4*x*y+y**2-j*(1+x**2*y**2)
eq(p*q.subs(x,y)-p.subs(x,y)*q,(x-y)*R)
H0=(x**2+4*x*y+y**2)**2+3*(1+x**2*y**2)**2
eq(R*R.xreplace({S.I:-S.I}),H0)
eq(H,3*H0.subs({x:x/3**S.Rational(1,4),y:y/3**S.Rational(1,4)}))
family=(x-y)**4+a*(x**4*y**4+6*x**2*y**2+4*x*y*(x**2+y**2)+1)
eq(family.subs(a,3),H0)
L=matrix(((x-y)*family)**2,10)
eq(L.extract([0,4],[2,10]).det(),2*a*(a-3)*(a+5))
assert matrix((x-y)*H0,5).det()==65536
print('auxiliary factorizations exact, spectrum at alpha=3',L.subs(a,3).eigenvals())
# Possible involutions and the inverse pair for e=2.
M=matrix(((x-y)*(x**2*y**2+c*x*y+h))**2,6)
eq(M.extract([0,2,4,6],[0,2,4,6]).det(), h**4)
eq(M.extract([1,5],[1,5]).det(),4*h**2)
N=matrix(((x-y)*(x**2-a*x*y+y**2))**2,6)
print('inverse graph antidiagonal',[S.factor(N[i,6-i]) for i in range(7)])
assert N.subs(a,-3).rank()==5 and N.subs(a,-1).rank()==3
# Cubic Bezout matrices in the monomial basis.
d,e,f=S.symbols('d e f')
A=S.Matrix([[a,b,c],[b,d,e],[c,e,f]])
J=S.Matrix([[0,0,-2],[0,1,0],[-2,0,0]])
B=J*A
eq(S.trace(B**2)-S.trace(B)**2,8*(a*f-b*e+c*(d-c)))
A0=matrix(R,2)
assert (J*A0*J*A0).applyfunc(S.expand)==4*J*A0.conjugate()
print('cubic matrix invariants and conjugation exact')
# A square-distance kernel alone does not guarantee an infinite rational set
# after an exterior inversion. Check a concrete denominator from each branch.
for p,D in [(P,10),(Q,6)]:
    v=p-S.Matrix([0,0,1])
    n=S.Poly(S.cancel(v.dot(v)).as_numer_denom()[0],x)
    assert n.degree()==D and S.gcd(n,n.diff()).degree()==0
    print('external inversion at (0,0,1), squarefree degree',D)
