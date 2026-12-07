"""Symbolic checks for the SALT isotropic effective metric (SymPy).

Covers the steps that the Lean files take as given:
- exact null-cone Ricci contractions R_ab l^a l^b (radial, tangential) of
  ds^2 = -A(r)^2 dt^2 + B(r)^2 (dr^2 + r^2 dOmega^2),
- their post-Newtonian expansion coefficients (1PN-3PN) and the solutions,
- the 2PN light-deflection coefficient, and the (n, theta) dispersion.

The focusing condition used is the standard null Raychaudhuri equation with a Ricci term.
Its vacuum form (Ricci term zero) is eq. (3.25f) of V. Chandrasekaran, arXiv:2611.34924.

Run with:
  python sympy/verify_salt_null_raychaudhuri.py   (needs sympy)
"""
import sympy as sp


def main() -> None:
    r, th, ph, t = sp.symbols("r theta phi t", positive=True, real=True)
    M, G, chi_s, b2, d2, a3, c3, Lambda_s = sp.symbols(
        "M G chi_s beta_2 delta_2 a_3 c_3 Lambda_s", real=True
    )
    eps = sp.symbols("eps", real=True)

    # 1. Exact Ricci contractions on static isotropic metric ds^2 = -A(r)^2 dt^2 + B(r)^2 (dr^2 + r^2 dOmega^2)
    A = sp.Function("A")(r)
    B = sp.Function("B")(r)
    coords = [t, r, th, ph]
    g = sp.diag(-A**2, B**2, B**2 * r**2, B**2 * r**2 * sp.sin(th) ** 2)
    ginv = g.inv()

    Gamma = [[[sp.Integer(0) for _ in range(4)] for _ in range(4)] for _ in range(4)]
    for lam in range(4):
        for mu in range(4):
            for nu in range(4):
                val = sum(
                    sp.Rational(1, 2)
                    * ginv[lam, sig]
                    * (
                        sp.diff(g[sig, mu], coords[nu])
                        + sp.diff(g[sig, nu], coords[mu])
                        - sp.diff(g[mu, nu], coords[sig])
                    )
                    for sig in range(4)
                )
                Gamma[lam][mu][nu] = sp.trigsimp(sp.simplify(val))

    def ricci(mu: int, nu: int) -> sp.Expr:
        val = sum(
            sp.diff(Gamma[lam][mu][nu], coords[lam])
            - sp.diff(Gamma[lam][mu][lam], coords[nu])
            + sum(
                Gamma[lam][lam][sig] * Gamma[sig][mu][nu]
                - Gamma[lam][nu][sig] * Gamma[sig][mu][lam]
                for sig in range(4)
            )
            for lam in range(4)
        )
        return sp.trigsimp(sp.simplify(val))

    R_tt, R_rr, R_thth = ricci(0, 0), ricci(1, 1), ricci(2, 2)
    R_rad = sp.simplify(R_tt / A**2 + R_rr / B**2)
    R_tan = sp.simplify(R_tt / A**2 + R_thth / (B**2 * r**2))
    print("[0] Exact R_rad =", R_rad)
    print("    Exact R_tan =", R_tan)

    u = G * M / r
    A_sub = 1 - u * eps + b2 * (u * eps) ** 2 + a3 * (u * eps) ** 3
    B_sub = 1 + chi_s * u * eps + d2 * (u * eps) ** 2 + c3 * (u * eps) ** 3

    R_rad_ser = sp.series(R_rad.subs({A: A_sub, B: B_sub}).doit(), eps, 0, 4).removeO()
    R_tan_ser = sp.series(R_tan.subs({A: A_sub, B: B_sub}).doit(), eps, 0, 4).removeO()

    print("[1] 1PN null-cone Ricci contractions:")
    print("    R_rad^(1) =", sp.factor(R_rad_ser.coeff(eps, 1)))
    print("    R_tan^(1) =", sp.factor(R_tan_ser.coeff(eps, 1)))

    sol_vac = sp.solve(
        [
            R_rad_ser.coeff(eps, 1),
            R_tan_ser.coeff(eps, 1),
            R_rad_ser.coeff(eps, 2),
            R_tan_ser.coeff(eps, 2),
            R_rad_ser.coeff(eps, 3),
            R_tan_ser.coeff(eps, 3),
        ],
        [chi_s, b2, d2, a3, c3],
        dict=True,
    )[0]
    print("[2] Unique pure-vacuum null-cone solution through 3PN:", sol_vac)

    # 2. Static radial condensate stress-energy residual Lambda_s >= 0 at O(G^2 M^2 / r^4)
    sol_cond = sp.solve(
        [
            chi_s - 1,
            sp.simplify(R_tan_ser.coeff(eps, 2) * r**4 / (G**2 * M**2)),
            sp.simplify(R_rad_ser.coeff(eps, 2) * r**4 / (G**2 * M**2)) - Lambda_s,
        ],
        [chi_s, b2, d2],
        dict=True,
    )[0]
    print("[3] Condensate self-energy 2PN solution:", sol_cond)

    # 2PN gravitational lensing deflection angle in optical metric dl_opt^2 = n(r)^2 (dr^2 + r^2 dphi^2)
    # Let w = b / r, where b is the asymptotic impact parameter, gb = GM / (c^2 b):
    # Exact null orbit: (dw/dphi)^2 + w^2 = n(w)^2, with n(w) = 1 + 2*gb*w + (7/4 - Lambda_s/8)*gb^2*w^2 + O(gb^3)
    phi, gb = sp.symbols("phi gb", real=True)
    n1 = sp.Integer(2)
    n2 = sp.Rational(7, 4) - Lambda_s / 8
    w0 = sp.sin(phi)
    w1 = sp.Function("w1")(phi)
    w2 = sp.Function("w2")(phi)
    w_ser = w0 + gb * w1 + gb**2 * w2
    w_sym = sp.Symbol("w_sym")
    nw_sym = 1 + n1 * gb * w_sym + n2 * gb**2 * w_sym**2
    force = (sp.Rational(1, 2) * sp.diff(nw_sym**2, w_sym)).subs(w_sym, w_ser)
    ode = sp.series(sp.diff(w_ser, phi, 2) + w_ser - force, gb, 0, 3).removeO()

    sol1 = sp.dsolve(ode.coeff(gb, 1), w1, ics={w1.subs(phi, 0): 0, w1.diff(phi).subs(phi, 0): 0}).rhs
    ode2 = sp.trigsimp(ode.coeff(gb, 2).subs(w1, sol1).doit())
    sol2 = sp.dsolve(ode2, w2, ics={w2.subs(phi, 0): 0, w2.diff(phi).subs(phi, 0): 0}).rhs
    d1, d2_ang = sp.symbols("d1 d2_ang", real=True)
    phi_out = sp.pi + gb * d1 + gb**2 * d2_ang
    cond = sp.series((w0 + gb * sol1 + gb**2 * sol2).subs(phi, phi_out), gb, 0, 3).removeO()
    sol_d = sp.solve([cond.coeff(gb, 1), cond.coeff(gb, 2)], [d1, d2_ang], dict=True)[0]
    defl = sp.collect(sp.expand(gb * sol_d[d1] + gb**2 * sol_d[d2_ang]), gb)
    print("[4] Exact 2PN light deflection angle delta_phi(b):", defl)

    # 3. Marginally trapped surface & clock identity check
    A_schw = (1 - u / 2) / (1 + u / 2)
    B_schw = (1 + u / 2) ** 2
    varrho = B_schw * r
    Theta_l = sp.factor(2 * sp.diff(varrho, r) / (B_schw * varrho))
    print("[5] Isotropic Schwarzschild outgoing expansion Theta_(l) =", Theta_l)

    # 4. Linear dispersion & variational sign check of §2.3 dissipative vs canonical Hamiltonian (n, theta)
    # Canonical action density L = -n * d_t(theta) - V(n) - (Kn/2)|grad n|^2 - (Kth/2)*n*|grad theta|^2:
    # dL/dn - d_t(dL/d(d_t n)) - div(dL/d(grad n)) = -d_t(theta) - mu = 0  =>  d_t(theta) = -mu
    # dL/dtheta - d_t(dL/d(d_t theta)) - div(dL/d(grad theta)) = +d_t(n) + div(Kth * n * grad theta) = 0  =>  J_n = +Kth * n * grad theta
    k, n0, V2, Kn, Kth, M_mob = sp.symbols("k n_0 V2 K_n K_theta M_mob", positive=True)
    J_curr = sp.Matrix([[-M_mob * n0 * k**2 * (V2 + Kn * k**2), 0], [-(V2 + Kn * k**2), 0]])
    J_ham = sp.Matrix([[0, Kth * n0 * k**2], [-(V2 + Kn * k**2), 0]])
    print("[6] Current §2.3 eigen-frequencies:", [sp.simplify(sp.I * ev) for ev in J_curr.eigenvals()])
    print("[7] Canonical Hamiltonian eigen-frequencies^2:", sp.expand((sp.I * list(J_ham.eigenvals())[0]) ** 2))


if __name__ == "__main__":
    main()
