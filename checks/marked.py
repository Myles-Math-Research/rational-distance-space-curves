"""Verify the marked nonic's coefficient table exactly, including the two end orbits."""
import sympy as s
x,y,u,C,S,t,T,B,R,k=s.symbols('x y u C S t T B R k')
# The constant and leading terms of a polynomial in u include both charts of rotations.
p,q=x-u,1+u*x
r,w=y-u,1+u*y
num=s.Poly((p**2*w**2+4*p*r*q*w+r**2*q**2)**2+3*(q**2*w**2+p**2*r**2)**2,x,y)
cos=1-28*u**2+70*u**4-28*u**6+u**8
sin=8*u-56*u**3+56*u**5-8*u**7
assert s.expand(cos**2+sin**2-(1+u**2)**8)==0
def one(i,j):
    f=s.Poly(num.nth(i,j),u)
    ac=f.nth(0)
    bs=f.nth(1)/8
    bc=(4*ac-f.nth(2))/32
    a=ac-bc
    assert s.expand(a*(1+u**2)**4+bc*cos+bs*sin-f.as_expr())==0
    return a+bc*C+bs*S
M=s.Matrix(5,5,one)
print('8 times the rotated coefficient matrix')
print(8*M)
assert M[4,4]==3*(7+C)/8
shift=s.cancel(-M[3,4]/(4*M[4,4]))
assert shift==S/(7+C)
# Normalize the leading coefficient after centering and setting unit speed at infinity.
L=s.Matrix(5,5,lambda i,j:s.binomial(i,j)*shift**(i-j)/k**j if i>=j else 0)
normal=k**8*L.T*M*L/M[4,4]
t=1-C
subs={T:k**2*t/(7+C)**2, B:k**3*S*(16+t)/(7+C)**3,
      R:k**4*(2-t)*(16+t)**2/(7+C)**4}
def unit(expr):
    p,q=s.cancel(expr).as_numer_denom()
    assert S not in q.free_symbols
    assert s.rem(p,S**2+C**2-1,S)==0, p
unit((T*R-B**2).subs(subs))
# Upper triangle by decreasing total degree.
values={
 (4,4):1,(3,4):0,(2,4):36*T,(3,3):96*T,
 (1,4):16*B,(2,3):96*B,
 (0,4):s.Rational(4,3)*(2*R+27*T**2),
 (1,3):s.Rational(64,3)*(R-27*T**2),(2,2):16*(4*R-27*T**2),
 (0,3):-192*T*B,(1,2):-1152*T*B,
 (0,2):48*T*(2*R+243*T**2),(1,1):128*T*(2*R+243*T**2),
 (0,1):64*B*(2*R+135*T**2),
 (0,0):16*(4*R**2+348*R*T**2+6561*T**4)}
for i in range(5):
    for j in range(5):
        unit(normal[i,j]-s.sympify(values[min(i,j),max(i,j)]).subs(subs))
print('25 entries checked, B^2 = T R')
z=s.Symbol('z')
assert s.cancel(s.diff((2-z)*(16+z)**2/z**2,z)+(z-8)**2*(z+16)/z**3)==0
for e in [1,-1]:
    print('C =',e, {name:s.cancel(v.subs({C:e,S:0})) for name,v in subs.items()})
print('Similarity invariant strictly decreasing on (0,2].')
