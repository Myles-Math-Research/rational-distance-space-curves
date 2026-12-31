"""Check the mark formula in the original coordinate and a direct Euclidean inversion."""
import sympy as s

x,y,t,u = s.symbols('x y t u')
r = s.sqrt(3)/u**2
c = (1 - 28*r + 70*r**2 - 28*r**3 + r**4)/(1+r)**4
z = s.cancel(1-c)
j = (2-z)*(16+z)**2/z**2
mark = (u**4+3)**2*(u**8-102*u**4+9)**2/(6*u**4*(u**4-3)**4)
assert s.cancel(s.cancel(j,extension=s.sqrt(3))-mark)==0
num,den = s.fraction(mark)
assert s.gcd(num,den)==1 and s.degree(num,u)>s.degree(den,u)
print('j(u) in the original coordinate verified, j(1) =', mark.subs(u,1))

# At P(1), invert directly and put t=1+1/x so the new mark is at infinity.
U,V=18*t-2*t**9,12*t**3*(3-t**4)
P=s.Matrix([9*t-54*t**5+t**9,U+V,U-V])/(9*(1+t**4)**2)
delta=P-P.subs(t,1)
norm=s.cancel(delta.dot(delta))
I=(delta/norm).applyfunc(lambda a:s.cancel(s.cancel(a).subs(t,1+1/x)))
v=I-I.subs(x,y)
def H(a,b):
    return (a*a+4*a*b+b*b)**2+(3+a*a*b*b)**2
Q=s.cancel(x**4*y**4*H(1+1/x,1+1/y)/52)
h=s.Poly(Q,x).nth(4)
k=s.Rational(3,13)
# Clear denominators before squaring to keep the intermediate polynomials small.
d=h*h.subs(y,x)
w=[s.cancel(a*d**2) for a in v]
assert all(a.is_polynomial(x,y) for a in w)
assert s.expand(sum(a**2 for a in w)-(k*(x-y)*Q*d)**2)==0
shift=-s.Poly(h,y).nth(3)/4
assert shift == -s.Rational(11,26)
h0=s.Poly(k**4*h.subs(y,y/k+shift),y)
assert h0.nth(4)==1 and h0.nth(3)==0
T,b=h0.nth(2)/36,h0.nth(1)/16
R=(s.Rational(3,4)*h0.nth(0)-27*T*T)/2
assert T>0 and b*b==T*R and R/T**2==mark.subs(u,1)==s.Rational(4232,3)
print('Inversion at P(1) in affine coordinates. Center shift',shift,'speed',k)
print('T, b, R =',T,b,R,'and j =',R/T**2)
# The similarity class j=1 is rationally realizable but 6 is not a rational square.
assert s.sqrt(6).is_rational is False
