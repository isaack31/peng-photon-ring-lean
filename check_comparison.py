# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy==1.14.0"]
# ///
"""Independent spherical calculation for the comparison with the 2016 metrics.

Use proper radial distance so that no step divides by the derivative of
the areal radius. All stresses include the factor 8π. Signature (-,+,+,+).
This script reads neither the Lean output nor the 4D connection calculation.
"""
import sympy as sp

s, M, ell, z, y, b = sp.symbols("s M ell z y b", positive=True)
N = sp.Symbol("N", integer=True, positive=True)
f = 1 - 2*M/s
count = 0


def eq(title, expr, target=0):
    global count
    delta = sp.factor(sp.cancel(sp.together(expr - target)))
    if delta != 0:
        delta = sp.simplify(delta)
    if delta != 0:
        raise ArithmeticError(f"{title}  {delta}")
    print("OK ", title)
    count += 1


def stress(A, B, R):
    """Spherical reduction of -A dt² + B ds² + R² dΩ², in the static region."""
    def D(h):
        return sp.diff(h, s) / sp.sqrt(B)

    phi = sp.log(A)/2
    rho = (1-D(R)**2)/R**2 - 2*D(D(R))/R
    pr = -(1-D(R)**2)/R**2 + 2*D(phi)*D(R)/R
    pt = D(D(phi)) + D(phi)**2 + (D(D(R)) + D(phi)*D(R))/R
    return tuple(map(sp.factor, (rho, pr, pt)))


# Conformal Schwarzschild metric. Keep Ω arbitrary through the reduction.
omega = sp.Function("omega", positive=True)(s)
A, B, R = f*omega**2, omega**2/f, s*omega
U = sp.cancel(A/R**2)
eq("Optical potential", U, f/s**2)
eq("Optical derivative", sp.diff(U, s), 2*(3*M-s)/s**4)
eq("Squared period divided by (2 pi)^2", 1/U.subs(s, 3*M), 27*M**2)
rho, pr, pt = stress(A, B, R)
eq("Tangential null sum for arbitrary Ω", rho+pt,
   2*(3*M-s)*sp.diff(omega, s)/(s**2*omega**3))

# Match ConformalComparison.lean. S(u) = Ω(3M u)^2, u = s/(3M).
S = omega**2
a = S.subs(s, 3*M)
j = (3*M)*sp.diff(S, s).subs(s, 3*M)
k = (3*M)**2*sp.diff(S, s, 2).subs(s, 3*M)
e0 = (3*j**2 - 4*a*(k + 3*j))/(108*M**2*a**3)
p0 = j*(4*a + j)/(36*M**2*a**3)
eq("Ring ratio squared for general S", (1/A).subs(s, 3*M), 3/a)
eq("Ring density for general S", rho.subs(s, 3*M), e0)
eq("Ring radial pressure for general S", pr.subs(s, 3*M), p0)
eq("Ring tangential pressure for general S", pt.subs(s, 3*M), -e0)
u = s/(3*M)
eq("Tangential null sum for general S", rho+pt,
   (1-u)*(3*M)*sp.diff(S, s)/(9*M**2*u**2*S**2))


def plug(expr, profile):
    return sp.factor(expr.subs(omega, profile).doit())


def ring_data(profile):
    return tuple(sp.factor(expr.subs(omega, profile).doit().subs(s, 3*M))
                 for expr in (1/A, rho, pr, pt))


# Modesto and Rachwał (115) at N=1 and the general integer family.
profile = (1+z*(3*M/s)**2)**N
p2, e, r, t = ring_data(profile)
den = 27*M**2*(1+z)**(2*N+2)
eq("Squared ratio for integer N", p2, 3/(1+z)**(2*N))
eq("Density for integer N", sp.powsimp(e*den), 4*N*(2-N)*z**2)
eq("Radial null sum for integer N", sp.powsimp((e+r)*den), 4*N*z*((2*N-1)*z-3))
eq("Tangential null sum at the ring", e+t)

# Check the sign in Lan, Miao and Zang (78) at arbitrary s.
profile_L = (1+ell**2/s**2)**N
lan = (-4*ell**2*N*s**(4*N-3)*(ell**2*(-2*M*N+M+N*s-s)+s**2*(s-3*M))
       / (ell**2+s**2)**(2*N+2))
eq("Lan et al. (78)", plug(rho, profile_L), lan)
eq("Areal derivative at N=1", sp.diff(s*profile_L.subs(N,1), s), 1-ell**2/s**2)
eq("Asymptotic density at N=1", sp.limit(s**4*lan.subs(N,1), s, sp.oo), -4*ell**2)
eq("Horizon derivative at N=1", sp.diff(s*profile.subs(N,1),s).subs(s,2*M), 1-9*z/4)
eq("Horizon derivative at N=2", sp.diff(s*profile.subs(N,2),s).subs(s,2*M),
   (1+9*z/4)*(1-27*z/4))
for n, parameter, value in [(1, sp.Rational(8,9), 9*sp.sqrt(3)/17),
                             (2, sp.Rational(4,9), 81*sp.sqrt(3)/169)]:
    at = {N:n, z:parameter}
    eq(f"Example N={n}", p2.subs(at), value**2)
    if sp.sign((e+r).subs(at)) != -1:
        raise ArithmeticError("Unexpected sign of the radial null sum")
eq("N=1, z=3", e.subs({N:1,z:3}), 1/(192*M**2))
eq("Squared ratio in the large-z limit", sp.limit(p2.subs(N,1),z,sp.oo), 0)

# The same ratio as in the shell family at b=4. Here R'(3M) vanishes.
eq("N=1, z=1, squared ratio", p2.subs({N:1,z:1}), sp.Rational(3,4))
eq("N=1, z=1, density", e.subs({N:1,z:1}), 1/(108*M**2))
eq("N=1, z=1, radial null sum", (e+r).subs({N:1,z:1}), -1/(54*M**2))
eq("N=1, tangential null sum", plug(rho+pt,profile_L.subs(N,1)),
   4*ell**2*s*(s-3*M)/(s**2+ell**2)**3)
eq("Areal turning point at the ring", sp.diff(s*profile_L.subs({N:1,ell:3*M}),s).subs(s,3*M))

# Modesto and Rachwał (110) and (117). y = (ℓ/3M)^n in each case.
p4, e4, r4, t4 = ring_data(sp.sqrt(1+y*(3*M/s)**4))
d4 = 27*M**2*(1+y)**3
eq("Power 4, squared ratio", p4, 3/(1+y))
eq("Power 4, density", e4, 4*y*(y-2)/d4)
eq("Power 4, radial null sum", e4+r4, 4*y*(y-5)/d4)
eq("Power 4, tangential null sum", e4+t4)
eq("Power 4, squared ratio at y=3", p4.subs(y,3), sp.Rational(3,4))

p5, e5, r5, t5 = ring_data(sp.sqrt(1+y*(3*M/s)**5))
eq("Power 5, squared ratio", p5, 3/(1+y))
eq("Power 5, density", e5, 5*y*(y-4)/(36*M**2*(1+y)**3))
eq("Power 5, radial pressure", r5, e5)
eq("Power 5, tangential pressure", t5, -e5)
eq("Power 5, density at y=9", e5.subs(y,9), 1/(160*M**2))
eq("Power 5, large-y limit", sp.limit(p5,y,sp.oo), 0)

# Use the same reduction for the shell. Here s is the areal radius.
F = (s-9)*(s-5)/s**2
H = sp.Function("H", positive=True)(s)
eh, rh, th = stress(H*F, 1/F, s)
eq("Shell, derivative of F/r²", sp.diff(F/s**2,s), -2*(s-6)*(s-15)/s**5)
eq("Shell, density", eh, 45/s**4)
eq("Shell, radial null sum", eh+rh, F*sp.diff(H,s)/(s*H))
eq("Shell, plateau angular pressure", th.subs(H,1+b).doit(), 45/s**4)
eq("Shell, ring density", eh.subs(s,15), sp.Rational(1,1125))
pc2 = sp.factor((1/(H*F)).subs(H,1+b).subs(s,15))
eq("Shell, squared ratio", pc2, 15/(4*(1+b)))
eq("Shell, b=4", pc2.subs(b,4), sp.Rational(3,4))
eq("Shell, large-b limit", sp.limit(pc2,b,sp.oo), 0)
eq("Squared periods at M=7, b=4, z=1", (15**2*pc2.subs(b,4))/(27*7**2),
   sp.Rational(5,14)**2)
print(f"{count} exact checks of the spherical reduction passed with SymPy {sp.__version__}.")
