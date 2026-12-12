# /// script
# requires-python = ">=3.10"
# dependencies = ["sympy==1.14.0"]
# ///
"""Independent four-dimensional check. No Lean output is read by this file."""
from itertools import product

import sympy as s

v, r, theta, phi = s.symbols("v r theta phi", real=True)
b = s.Symbol("b", positive=True)
coords = (v, r, theta, phi)
axes = range(4)


def check(name, expr):
    """Fail in optimized Python too. Compare exact expressions only."""
    items = list(expr) if isinstance(expr, s.MatrixBase) else [expr]
    for item in items:
        if s.factor(s.trigsimp(item)) != 0:
            raise ValueError(f"{name}: nonzero residual {item}")
    print(f"OK  {name}")


def curvature(g, point=None):
    """Compute Γ and mixed Ricci from the metric jet, without spherical formulas.

    Substitution, when requested, takes place only after both derivatives.
    The derivative of the inverse follows from differentiating g⁻¹g = I.
    """
    def at(m):
        return m.subs(point) if point else m

    inv = at(g).inv()
    dg = [at(g.diff(x)) for x in coords]
    ddg = [[at(g.diff(x, y)) for x in coords] for y in coords]
    dinv = [-inv * d * inv for d in dg]

    def c(d, m, i, j):
        return d[i][m, j] + d[j][m, i] - d[m][i, j]

    def gamma(k, i, j):
        return sum(inv[k, m] * c(dg, m, i, j) for m in axes) / 2

    def dgamma(l, k, i, j):
        return sum(dinv[l][k, m] * c(dg, m, i, j)
                   + inv[k, m] * c(ddg[l], m, i, j) for m in axes) / 2

    def ricci(i, j):
        return sum(dgamma(k, k, i, j) - dgamma(j, k, i, k)
                   + sum(gamma(k, k, m) * gamma(m, i, j)
                         - gamma(k, j, m) * gamma(m, i, k)
                         for m in axes) for k in axes)

    return gamma, inv * s.Matrix(4, 4, ricci)


def static_reduction():
    a, f = (s.Function(k)(r) for k in ("A", "F"))
    g = s.diag(-a, 1/f, r**2, r**2 * s.sin(theta)**2)
    _, ric = curvature(g)
    da, df = a.diff(r), f.diff(r)
    c = -f*a.diff(r, 2)/(2*a) - df*da/(4*a) + f*da**2/(4*a**2)
    rt = c - f*da/(r*a)
    rr = c - df/r
    rs = (1-f)/r**2 - df/(2*r) - f*da/(2*r*a)
    check("all 16 entries of mixed Ricci tensor used in Lean",
          ric - s.diag(rt, rr, rs, rs))
    ein = ric - s.eye(4) * s.trace(ric)/2
    check("density reduction", -ein[0, 0] - (1-f-r*df)/r**2)
    check("radial null energy", ein[1, 1] - ein[0, 0] - f/r*(da/a - df/f))


def family():
    f = (r-9)*(r-5)/r**2
    h = 1 + b/(1+(r-15)**4)
    a = f*h
    potential = a/r**2
    check("density", (1-f-r*f.diff(r))/r**2 - 45/r**4)
    check("radial null energy at b=4 and r=16",
          (f*h.diff(r)/(r*h)).subs({r:16, b:4}) + s.Rational(77, 3072))
    check("potential gap for the base metric",
          s.Rational(4, 3375) - f/r**2
          - (r-15)**2*(4*r**2 + 120*r - 675)/(3375*r**4))
    check("nondegenerate maximum", potential.diff(r, 2).subs(r, 15)
          + 2*(1+b)/84375)
    check("asymptotic normalization", s.limit(a, r, s.oo) - 1)
    check("asymptotic mass", s.limit(r*(1-f)/2, r, s.oo) - 7)

    # Recompute in ingoing coordinates, including the off-diagonal term.
    g = s.diag(-a, 0, r**2, r**2 * s.sin(theta)**2)
    g[0, 1] = g[1, 0] = s.sqrt(h)
    check("regular radial block across r=9", g[:2, :2].det() + h)
    p = {r:15, theta:s.pi/2}
    gamma, ric = curvature(g, p)
    ein = ric - s.eye(4)*s.trace(ric)/2
    check("Einstein tensor at the orbit for all b", ein - s.diag(-1, -1, 1, 1)/1125)
    omega = s.sqrt(potential.subs(p))
    k = s.Matrix([1, 0, 0, omega])
    check("null tangent", k.T*g.subs(p)*k)
    acceleration = s.Matrix([sum(gamma(i, j, l)*k[j]*k[l]
                                 for j, l in product(axes, repeat=2)) for i in axes])
    check("affinely parametrized geodesic", acceleration)
    check("squared period ratio", 1/(15*omega)**2 - 15/(4*(1+b)))
    check("local speed", 15*omega/s.sqrt(a.subs(p)) - 1)


def shell():
    """Independent checks for the finite shell. The endpoints are handled
    by the flatness proof in ShellProfile, not by formal substitution at
    the poles of the formula valid only on the open transition interval.
    """
    R, d, x = s.symbols("R d x", positive=True)
    f = (r - 9)*(r - 5)/r**2
    q, p = s.exp(-1/x), s.exp(-1/(1-x))
    step = q/(q+p)
    check("strict derivative formula for the open transition",
          step.diff(x) - step*(1-step)*(x**-2 + (1-x)**-2))
    t = (R + d - r)/d
    check("orientation and width of the shell", t.diff(r) + 1/d)
    check("cutoff at inner edge", t.subs(r, R) - 1)
    check("cutoff at outer edge", t.subs(r, R+d))
    check("bare optical potential derivative",
          (f/r**2).diff(r) + 2*(r-6)*(r-15)/r**5)

    # Work in the nonsingular ingoing chart. u = (log H)/2 is arbitrary.
    u = s.Function("u")(r)
    e = s.exp(u)
    g = s.diag(-f*e**2, 0, r**2, r**2*s.sin(theta)**2)
    g[0, 1] = g[1, 0] = e
    _, ric = curvature(g)
    ein = ric - s.eye(4)*s.trace(ric)/2
    rho = 45/r**4
    pr_extra = 2*f*u.diff(r)/r
    pt_extra = f*(u.diff(r, 2) + u.diff(r)**2) + (3*f.diff(r)/2 + f/r)*u.diff(r)
    rn = s.diag(-rho, -rho, rho, rho)
    residual = s.diag(0, pr_extra, pt_extra, pt_extra)
    residual[0, 1] = 2*u.diff(r)/(r*e)
    check("all 16 ingoing Einstein entries for arbitrary u", ein - rn - residual)
    flat = {u.diff(r): 0, u.diff(r, 2): 0}
    check("both constant regions and endpoints", ein.subs(flat) - rn)
    check("Einstein tensor on the event horizon", ein.subs(flat).subs(r, 9) - rn.subs(r, 9))
    check("Einstein tensor at the photon ring", ein.subs(flat).subs(r, 15)
          - s.diag(-1, -1, 1, 1)/1125)
    check("conservation of the pressure correction",
          pr_extra.diff(r) + pr_extra*(f.diff(r)/(2*f) + u.diff(r))
          + 2*(pr_extra - pt_extra)/r)

    # Maxwell field with charge squared 45. Volume density in the polar chart
    # is exp(u) r^2 sin(theta). The raised flux is independent of r.
    field = s.zeros(4)
    field[0, 1] = s.sqrt(45)*e/r**2
    field[1, 0] = -field[0, 1]
    raised = g.inv() * field * g.inv()
    check("Maxwell flux", e*r**2*raised[0, 1] + s.sqrt(45))
    contraction = raised * field.T
    check("Maxwell stress in the ingoing chart",
          2*contraction - s.eye(4)*s.trace(contraction)/2 - rn)

    # Outgoing radial tangent of Killing energy 1: k^r = exp(-u).
    k = s.Matrix([2/(f*e**2), 1/e, 0, 0])
    check("null radial tangent", k.T*g*k)
    check("unit Killing energy", (g*k)[0] + 1)
    check("radial crossing integrand including affine measure",
          (k.T*g*ein*k)[0]*e + 2*s.diff(1/e, r)/r)

    v_inner = f*(1+b)/r**2
    check("shell family's nondegenerate ring",
          v_inner.diff(r, 2).subs(r, 15) + 2*(1+b)/84375)
    check("shell family's squared period ratio",
          1/(15**2*v_inner.subs(r, 15)) - 15/(4*(1+b)))


def conformal_precedents():
    """Evaluate the old conformal metrics at r=3M in their own coordinates.
    r is the Schwarzschild coordinate here, not the physical areal radius.
    Compute G after differentiation, without dividing by the areal derivative.
    """
    M, L = s.symbols("M L", positive=True)
    f = 1 - 2*M/r
    z = L**2/(9*M**2)
    for n in (1, 2):
        c = (1 + L**2/r**2)**(2*n)
        g = s.diag(-c*f, c/f, c*r**2, c*r**2*s.sin(theta)**2)
        _, ric = curvature(g, {r:3*M, theta:s.pi/2})
        ein = ric - s.eye(4)*s.trace(ric)/2
        expected = 4*z**2/(27*M**2*(1+z)**4) if n == 1 else 0
        check(f"conformal N={n}: comoving density times 8 pi", -ein[0, 0] - expected)
        check(f"conformal N={n}: optical potential", -g[0, 0]/g[2, 2] - f/r**2)
        check(f"conformal N={n}: squared ratio",
              -1/g[0, 0].subs(r, 3*M) - 3/(1+z)**(2*n))

    # Two powers from Modesto & Rachwał (117). Differentiate in four
    # dimensions before restricting to the photon ring. The power-five
    # test makes no regularity assumption at the centre.
    y = s.Symbol("y", positive=True)
    for n in (4, 5):
        c = 1 + y*(3*M/r)**n
        g = s.diag(-c*f, c/f, c*r**2, c*r**2*s.sin(theta)**2)
        _, ric = curvature(g, {r:3*M, theta:s.pi/2})
        ein = ric - s.eye(4)*s.trace(ric)/2
        if n == 4:
            rho = 4*y*(y-2)/(27*M**2*(1+y)**3)
            pr = -4*y/(9*M**2*(1+y)**3)
        else:
            rho = pr = 5*y*(y-4)/(36*M**2*(1+y)**3)
        check(f"power {n}: all mixed Einstein components at the ring",
              ein - s.diag(-rho, pr, -rho, -rho))


if __name__ == "__main__":
    static_reduction()
    family()
    shell()
    conformal_precedents()
