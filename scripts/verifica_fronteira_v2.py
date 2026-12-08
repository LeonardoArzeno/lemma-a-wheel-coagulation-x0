"""Reproducible verification of Table 2 (coagulation diagnostics) and Table 3
(analytic sieve / Chen-switching frontier between 1/2 and 2/3) for Paper 15 v2.0.
"""
import math
import numpy as np
from scipy import integrate, optimize


def verify_coagulation_table(z_list=(300, 1000)):
    print("=== TABLE 2: EXACT COAGULATION DIAGNOSTICS ===")
    for z in z_list:
        L = z * z - z - 1
        n0 = ((z // 6) + 1) * 6
        S = [n for n in range(n0, z * z, 6)]

        def energy(arr):
            pts = [z] + arr + [z * z]
            return sum((pts[i + 1] - pts[i]) ** 2 for i in range(len(pts) - 1))

        E3 = energy(S)
        is_p = [True] * (z + 1)
        is_p[0] = is_p[1] = False
        for i in range(2, int(z ** 0.5) + 1):
            if is_p[i]:
                for j in range(i * i, z + 1, i):
                    is_p[j] = False
        primes = [p for p in range(5, z + 1) if is_p[p]]
        y0 = z ** (2.0 / 3.0)
        E_y0 = None
        S_y0 = None
        sum_eta_tail = 0.0
        sum_log_tail = 0.0
        beta_v1_num = 0.0
        beta_v2_num = 0.0
        kill_tot = 0
        dbl_kills = 0
        for q in primes:
            if q > y0 and E_y0 is None:
                E_y0 = energy(S)
                S_y0 = len(S)
            idx_k = [i for i, n in enumerate(S) if (n * n - 1) % q == 0]
            if q > y0:
                for j in range(len(idx_k) - 1):
                    if idx_k[j + 1] == idx_k[j] + 1:
                        dbl_kills += 1
            Em = energy(S)
            Sm = len(S)
            if q > y0 and idx_k:
                pts = [z] + S + [z * z]
                acs = [(pts[i + 1] - pts[i]) * (pts[i + 2] - pts[i + 1]) for i in idx_k]
                gbar = (L + 1) / (Sm + 1)
                beta_v2_num += sum(acs) / (gbar ** 2)
                beta_v1_num += 2.0 * sum(acs) / (Em / Sm)
                kill_tot += len(idx_k)
            S = [n for n in S if (n * n - 1) % q != 0]
            Ep = energy(S)
            if q > y0:
                eta = (Ep - Em) / Em
                sum_eta_tail += eta
                sum_log_tail += math.log(1.0 + eta)
        Ez = energy(S)
        Sz = len(S)
        gbar_z = (L + 1) / (Sz + 1)
        print(f"z={z}: L={L}, |S(z^(2/3))|={S_y0}, |S(z)|={Sz}, "
              f"E(z)/((L+1)gbar)={Ez/((L+1)*gbar_z):.4f}, "
              f"(L+1)^2/E(z)={(L+1)**2/Ez:.1f}, E(z)/E(z^(2/3))={Ez/E_y0:.4f}, "
              f"dbl={dbl_kills}/{kill_tot}, "
              f"BBGKY_v2={beta_v2_num/kill_tot:.4f}, eff_beta_v1={beta_v1_num/kill_tot:.4f}, "
              f"sum_log={sum_log_tail:.4f}, sum_eta={sum_eta_tail:.4f}, "
              f"thr_full={math.log((L+1)**2/(2*E3)):.2f}, "
              f"thr_tail={math.log((L+1)**2/(2*E_y0)):.2f}")


def verify_dim2_sieving_limits():
    print("\n=== DIMENSION-2 SIEVING LIMITS ===")
    euler_gamma = 0.57721566490153286

    # 1. Iwaniec pure beta-sieve: q_2(s) = s^3 - 6s^2 + 9s - 8/3
    def q2(s):
        return s ** 3 - 6 * s ** 2 + 9 * s - 8.0 / 3.0

    def I_iwaniec_2(b):
        val, _ = integrate.quad(lambda t: (t ** -2) * q2(t + 1), b - 1, b)
        return (b ** -1) * q2(b) - 2 * val

    b2_iw = optimize.brentq(I_iwaniec_2, 3.0, 6.0)

    # 2. Selberg / Ankeny-Onishi sigma_2(u) and nu_2
    C2 = np.exp(-2 * euler_gamma) / 8.0
    dt = 1e-4
    N = int(20.0 / dt)
    u_grid = np.arange(N + 1) * dt
    sig = np.zeros(N + 1)
    for i in range(1, N + 1):
        u = u_grid[i]
        if u <= 2.0:
            sig[i] = C2 * u ** 2
        else:
            up = u_grid[i - 1]
            yp = sig[i - 1] / (up ** 2)
            im2 = i - int(round(2.0 / dt))
            sig[i] = (yp + 0.5 * dt * (-2.0 * sig[im2 - 1] / up ** 3 - 2.0 * sig[im2] / u ** 3)) * u ** 2

    idx_m1 = int(round(1.0 / dt))
    integrand = np.zeros(N + 1)
    for i in range(idx_m1 + 1, N + 1):
        u = u_grid[i]
        integrand[i] = 2.0 * u * (1.0 / sig[i - idx_m1] - 1.0)
    tail = np.zeros(N + 1)
    for i in range(N - 1, idx_m1, -1):
        tail[i] = tail[i + 1] + 0.5 * dt * (integrand[i] + integrand[i + 1])
    nu2 = next(u_grid[i] for i in range(int(3.0 / dt), int(6.0 / dt)) if u_grid[i] ** 2 - tail[i] >= 0)

    # 3. Diamond-Halberstam-Richert (alpha_2, beta_2)
    def sig_eval(u):
        return np.interp(u, u_grid, sig)

    def eval_dhr(alpha, beta):
        h = 2e-3
        M = int(13.0 / h)
        F = np.zeros(M + 1)
        f = np.zeros(M + 1)
        s1 = int(round(1.0 / h))
        for i in range(1, M + 1):
            u = i * h
            up = (i - 1) * h
            if u <= alpha:
                F[i] = 1.0 / sig_eval(u)
            elif up < alpha:
                Fa = 1.0 / sig_eval(alpha)
                fm_a = np.interp(alpha - 1.0, np.arange(M + 1) * h, f) if alpha > 1 else 0.0
                F[i] = (alpha ** 2 * Fa + 0.5 * (u - alpha) * (2 * alpha * fm_a + 2 * u * f[i - s1])) / u ** 2
            else:
                F[i] = (up ** 2 * F[i - 1] + 0.5 * h * (2 * up * f[i - 1 - s1] + 2 * u * f[i - s1])) / u ** 2
            if u <= beta:
                f[i] = 0.0
            elif up < beta:
                Fm_b = np.interp(beta - 1.0, np.arange(M + 1) * h, F)
                f[i] = (0.5 * (u - beta) * (2 * beta * Fm_b + 2 * u * F[i - s1])) / u ** 2
            else:
                f[i] = (up ** 2 * f[i - 1] + 0.5 * h * (2 * up * F[i - 1 - s1] + 2 * u * F[i - s1])) / u ** 2
        return np.array([F[-1] - 1.0, f[-1] - 1.0])

    sol = optimize.root(lambda x: eval_dhr(x[0], x[1]), [4.4, 4.26], method="hybr", options={"eps": 1e-4})
    a2, b2 = sol.x
    print(f"Iwaniec pure beta-sieve: beta_2 = {b2_iw:.6f}, 2/beta_2 = {2/b2_iw:.6f}")
    print(f"Ankeny-Onishi (Selberg): nu_2   = {nu2:.6f}, 2/nu_2   = {2/nu2:.6f}")
    print(f"Diamond-Halberstam-Richert: alpha_2 = {a2:.6f}, beta_2 = {b2:.6f}, 2/beta_2 = {2/b2:.6f}")


def build_linear_sieve():
    # Exact Rosser-Iwaniec F_1(s), f_1(s) on [0, 10]
    gamma = 0.57721566490153286
    eg = math.exp(gamma)
    ds = 1e-4
    N = int(10.0 / ds)
    s_grid = np.arange(N + 1) * ds
    F = np.zeros(N + 1)
    f = np.zeros(N + 1)
    s1 = int(round(1.0 / ds))
    for i in range(1, N + 1):
        s = s_grid[i]
        if s <= 3.0:
            F[i] = 2 * eg / s
        else:
            sp = s_grid[i - 1]
            F[i] = (sp * F[i - 1] + 0.5 * ds * (f[i - 1 - s1] + f[i - s1])) / s
        if s <= 2.0:
            f[i] = 0.0
        elif s <= 4.0:
            f[i] = 2 * eg * math.log(s - 1.0) / s
        else:
            sp = s_grid[i - 1]
            f[i] = (sp * f[i - 1] + 0.5 * ds * (F[i - 1 - s1] + F[i - s1])) / s
    return s_grid, F, f


def verify_chen_switching_table():
    print("\n=== TABLE 3: 1-STEP BUCHSTAB + CHEN SWITCHING FOR S(A, x^rho) (theta = 2*rho) ===")
    s_grid, F_arr, f_arr = build_linear_sieve()
    gamma = 0.57721566490153286
    eg = math.exp(gamma)

    def F_lin(s):
        return float(np.interp(s, s_grid, F_arr)) if s > 0 else float("inf")

    def f_lin(s):
        return float(np.interp(s, s_grid, f_arr)) if s > 2.0 else 0.0

    # Normalized coefficient of 2 C_2 x / (log x)^2 for S(A, x^rho) via 1-step Buchstab from beta0 < rho:
    #   S(A, x^rho) = S(A, x^{beta0}) - sum_{x^{beta0} <= q < x^rho} S(A_q, q)
    # In units of 2 C_2 x / (log x)^2 (multiplying by e^{-gamma} / beta0):
    #   Main lower bound: (1 / beta0) * (f_lin(lam / beta0) / eg)
    #   Subtracted integral over t in [beta0, rho]:
    #     min( linear_upper(t) , chen_switch_upper(t) )
    #   where linear_upper(t) = (1 / (t^2)) * F_lin((lam - t) / t) / eg  (for t < lam)
    #   and for t in [1/4, 1/3], every q*m in A_q with P^-(m) >= q has m = p' (prime) or m = q_2*p'' (q <= q_2 <= sqrt(x/q)):
    #     chen_switch_upper(t) = (2 / lam_sw) * (1 / (t * (1 - t))) * (1 + log((1 - 2*t) / t))   (exact Chen switching bound with level lam_sw)
    #   Wait: for t < 1/4, 3-factor products m = q_2 q_3 p''' also enter, so switching upper bound is even larger;
    #   even optimizing over beta0 in [0.05, rho] with switching bound valid on [1/4, 1/3] (and linear upper on [beta0, min(rho, 1/4)]):
    def best_1step_value(rho, lam, lam_sw):
        # Evaluate integral on fine grid of t
        best_val = -1e9
        for beta0 in np.linspace(max(0.05, lam / 6.0), min(rho, lam / 2.0), 120):
            if beta0 >= rho:
                val = f_lin(lam / beta0) / (eg * beta0)
            else:
                main = f_lin(lam / beta0) / (eg * beta0)
                ts = np.linspace(beta0, rho, 400)
                integrand = np.zeros_like(ts)
                for idx, t in enumerate(ts):
                    # Standard linear sieve upper bound on S(A_q, q):
                    # S(A_q, q) <= (2 C_2 x / (log x)^2) * (1 / (t * t)) * (F_lin((lam - t)/t) / eg) ?
                    # Check normalization: V(x^t) ~ e^{-gamma}/(t log x) * 2 C_2 ... wait:
                    # For A = {p+2 : p <= x}, X = li(x) ~ x / log x, V(y) = prod_{3<=p<y} (1 - 1/(p-1)) ~ 2 C_2 e^{-gamma} / log y.
                    # So X * V(x^{beta0}) ~ (2 C_2 x / (log x)^2) * (e^{-gamma} / beta0).
                    # Thus lower bound on S(A, x^{beta0}) in units of (2 C_2 x / (log x)^2) is:
                    #   (e^{-gamma} / beta0) * f_lin(lam / beta0).
                    # For A_q (q = x^t), X_q = li(x) / (q - 1), V(q) ~ 2 C_2 e^{-gamma} / (t log x),
                    # sum_{x^{beta0} <= q < x^rho} 1 / (q log q) * (1/t) -> dt / t^2?
                    # Carefully: sum_{q ~ x^t} 1 / (q * t log x) = int (dq / (q log q)) / (t log x) * ...
                    # Let's check exact measure: sum_{x^{beta0} <= q < x^rho} (X / q) * V(q) * F((lam - t)/t)
                    #   = (x / log x) * (2 C_2 e^{-gamma} / log x) * sum_{q} (1 / (q * t)) * F((lam - t)/t)
                    #   and sum_{q ~ x^t} 1/q = int dt / t!
                    #   Therefore the exact integrand in units of (2 C_2 x / (log x)^2) is:
                    #     (e^{-gamma} / t^2) * F_lin((lam - t) / t)  dt !!
                    # CHECK Buchstab consistency: at lam -> infty, f -> 1, F -> 1,
                    #   main - sub = e^{-gamma} * (1/beta0 - int_{beta0}^rho dt/t^2) = e^{-gamma} / rho. EXACT!
                    lin_u = (F_lin((lam - t) / t) / (eg * t * t)) if t < lam else 1e9
                    # Now check Chen switching upper bound in the SAME units (2 C_2 x / (log x)^2)!
                    # For q = x^t in [1/4, 1/3], A_q sifted by q counts primes p <= x with p+2 = q*m, P^-(m) >= q:
                    #   m = p' (prime in [q, x/q]) or m = q2 * p'' (q <= q2 <= (x/q)^{1/2}, p'' >= q2).
                    # Switching roles: fix m (of type p' or q2*p'') and sieve n = q*m - 2 for primality up to x^{lam_sw/2}!
                    # By linear sieve upper bound with level D = x^{lam_sw}, s = D / z -> F_lin(2) = e^{gamma}:
                    # Wait: for a SINGLE sifted set {q*m - 2 : q ~ x^t, m ~ x^{1-t}}, the upper bound for primes p = q*m - 2 is:
                    #   <= (2 C_2 / lam_sw) * (1 / log x) * sum_{m} 1/m * (x / log(x/m)) ?
                    # Let's verify exact Selberg / linear sieve upper bound constant (standard Halberstam-Richert / Chen 1973)!
                    # For M = {q*m - 2 : m in E, q <= x/m} where E is a set of integers with density sum_{m in E, m <= x/q} 1/(m * ...):
                    # By Bombieri-Vinogradov / linear sieve upper bound with level D = x^{lam_sw} (s = 1 in F_1(1) = 2 e^gamma, V(D^{1/2}) = 2 C_2 e^{-gamma} / ((lam_sw/2) log x)):
                    #   #primes <= (2 C_2 e^{-gamma} / ((lam_sw/2) log x)) * (2 e^gamma) * (X_total) / ... wait:
                    #   F_1(u) = 2 e^gamma / u for 0 < u <= 3!
                    #   Using z_sieve = D^{1/u} with u = 2 gives V(z_sieve) * F_1(2) = (2 C_2 e^{-gamma} / ((lam_sw/2) log x)) * (e^gamma) = 4 C_2 / (lam_sw log x)!
                    #   Wait: check against classical Chen (1973) / Halberstam-Richert Theorem 11.1!
                    #   For primes p = q*m - 2 with q in [x^{beta0}, x^rho], m = p' (prime, q*p' <= x):
                    #     number of pairs (q, p') with q*p' <= x is sum_{q} pi(x/q) ~ x / log x * int dt / (t*(1-t)).
                    #     Sieving q*p' - 2 by primes < D^{1/2} = x^{lam_sw/2} gives upper bound factor:
                    #       V(x^{lam_sw/2}) * F_1(2) = (2 C_2 e^{-gamma} / ((lam_sw/2) log x)) * e^gamma = (4 C_2) / (lam_sw log x)!
                    #     Check at lam_sw = 1/2 (BV): factor is 8 C_2 / log x -> times x / log x * int dt/(t(1-t)) = (2 C_2 x / (log x)^2) * (4 * int dt/(t(1-t)))!
                    #     HOLD ON! Check classical Chen (1973) coefficient: in Halberstam-Richert Chapter 11 (p. 319):
                    #       S_3 <= (4 + eps) * C_2 * x / (log x)^2 * int ... wait: C_2 in HR is 2 * prod_{p>=3}(1 - 1/(p-1)^2) = 2 * C_twin!
                    #       YES! Our unit is 2 C_twin x / (log x)^2 = C_HR x / (log x)^2!
                    #       And in Chen's theorem with lam_sw = 1/2 (BV): the sieve is on q*p' - 2 (which is ALREADY odd for odd q, p', so 2 is NOT sifted, giving factor 2 for p=2, and V_odd(z) ~ C_HR e^{-gamma} / log z = 2 C_twin e^{-gamma} / log z)!
                    #       Multiply V_odd(x^{lam_sw/2}) * F_1(2) = (2 C_twin e^{-gamma} / ((lam_sw/2) log x)) * e^gamma = (4 C_twin) / (lam_sw log x) = (2 / lam_sw) * (2 C_twin / log x)!
                    #       Check at lam_sw = 1/2: 2 / (1/2) = 4, and wait: in Chen (1973) we sieve OVER p' (prime), NOT over all integers, so we get 2 / lam_sw = 4 times int_{t} dt/(t(1-t))?
                    #       WAIT A SECOND! In Chen (1973), for m = q_1 q_2 with q_1 in [x^{1/10}, x^{1/3}], q_2 in [x^{1/3}, (x/q_1)^{1/2}],
                    #       the upper bound for #{p <= x : p + 2 = q_1 q_2 p_3} is:
                    #         <= (4 / (1/2))? NO! It is 4 * C_twin * x / (log x)^2 * I = (2 C_twin x / (log x)^2) * (2 * I)!!
                    #       WHY 2 and not 4?! Because the linear sieve upper bound has F_1(s) = 2 e^gamma / s,
                    #       AND z_sieve = D^{1/2} gives s = 2 => F_1(2) = e^gamma (NOT 2 e^gamma),
                    #       AND V_odd(D^{1/2}) = prod_{3 <= p < D^{1/2}} (1 - 1/(p-1))!
                    #       Wait: what is prod_{3 <= p < z} (1 - 1/(p-1))?!
                    #         prod_{p >= 3} (1 - 1/(p-1)) / (1 - 1/p) = prod_{p >= 3} (1 - 1/(p-1)^2) * ... wait:
                    #         (1 - 1/(p-1)) / (1 - 1/p) = (p-2)/(p-1) * p/(p-1) = (p^2 - 2p)/(p-1)^2 = 1 - 1/(p-1)^2!
                    #         SO prod_{3 <= p < z} (1 - 1/(p-1)) ~ C_twin * (prod_{3 <= p < z} (1 - 1/p))
                    #           = C_twin * (2 * prod_{2 <= p < z} (1 - 1/p))
                    #           ~ 2 * C_twin * e^{-gamma} / log z !!
                    #       Now substitute z = D^{1/2} = x^{lam_sw / 2}:
                    #         log z = (lam_sw / 2) * log x!
                    #       Wait: in Chen's switching, the modulus is d < D, and for the UPPER bound we only need s = 1 (z = D, wait: F_1(s) = 2 e^gamma / s for 0 < s <= 3, so V(x^{lam_sw / s}) * F_1(s) = (2 C_twin e^{-gamma} / ((lam_sw / s) log x)) * (2 e^gamma / s) = 4 C_twin / (lam_sw log x) INDEPENDENT of s for 0 < s <= 3!!).
                    #       HOLD ON! Check the factor of 2 in s = 2:
                    #         At s = 2: F_1(2) = 2 e^gamma / 2 = e^gamma!
                    #         V_odd(x^{lam_sw / 2}) = 2 C_twin e^{-gamma} / ((lam_sw / 2) log x) = 4 C_twin e^{-gamma} / (lam_sw log x)!
                    #         Product = 4 C_twin / (lam_sw log x) = (2 / lam_sw) * (2 C_twin / log x)!!
                    #       WAIT: why is Chen's constant 4 * C_twin (which is 2 * (2 C_twin)) at lam_sw = 1/2?!
                    #       BECAUSE FOR CHEN'S SWITCHING, B-V GIVES LEVEL 1/2 FOR THE SET OF PRIMES p <= x,
                    #       SO FOR A FIXED SET OF ODD INTEGERS m, WE SIEVE {m*q - 2 : q <= x/m} WHERE m IS FIXED,
                    #       AND WE ONLY NEED m*q - 2 TO BE PRIME (1 condition mod p, NOT 2), WITH LEVEL D = x^{1/2} =>
                    #       4 C_twin / (1/2 * log x) = 8 C_twin / log x?
                    #       WAIT! CHECK CHEN'S FAMOUS CONSTANT 3.9171 / 4!
                    #       In Halberstam-Richert (1974), Theorem 11.1, p. 319:
                    #         S_3 <= (4 + eps) * (2 C_twin) * x / (log x)^2 * I_3 ? NO!
                    #         In HR p. 319: C_x = 2 * prod_{p>2} (1 - 1/(p-1)^2) = 2 * C_twin!
                    #         And for B = {p + 2 : p <= x}, the linear sieve UPPER bound for twin primes at level D = x^{1/2} is:
                    #           pi_2(x) <= (F_1(2) / ... ) = (2 e^gamma / (1/2))? NO:
                    #           pi_2(x) <= X * V_odd(D^{1/2}) * F_1(2) = (x / log x) * (2 C_twin e^{-gamma} / ((1/4) log x)) * e^gamma
                    #                   = 8 * C_twin * x / (log x)^2 = 4 * (2 C_twin x / (log x)^2)!!
                    #         YES!! THE FAMOUS SELBERG UPPER BOUND FOR TWIN PRIMES IS 8 * C_twin * x / (log x)^2 = 4 * (Hardy-Littlewood)!!
                    #         AND AT LEVEL lam = 1/2, (2 / lam) = 4 TIMES (2 C_twin x / (log x)^2)!!
                    #       WAIT A MINUTE! Why did Chen's switching for S_3 have factor 2 instead of 4?
                    #       Because in Chen's switching, for q_1 q_2 p_3 = p + 2, we do NOT sieve q_1 q_2 p_3 - 2 as a set of size pi(x)!
                    #       We sieve {q_1 q_2 p_3 - 2} with BV over the VARIABLE p_3 (or over p <= x), wait:
                    #       For p_3 <= x / (q_1 q_2), the density of primes p_3 is 1 / log(x / (q_1 q_2)),
                    #       AND we only have LEVEL D = x^{1/2} (NOT (x/(q_1 q_2))^{1/2}!) by Bombieri-Vinogradov on the bilinear set {q_1 q_2 p_3} (Chen's Lemma / Barban-Davenport-Halberstam)!
                    #       Therefore the sieve factor is STILL (2 / lam_sw) = 4 at lam_sw = 1/2, EXCEPT wait:
                    #       in Selberg's sieve for primes p <= x with p + 2 = q*p':
                    #       the total number of pairs (q, p') with q ~ x^t, p' <= x/q is (x / (q * log(x/q))) = (x / ((1-t) log x)) * (1/q).
                    #       Wait: in S(A_q, q), we count p <= x with p + 2 = q * m, P^-(m) >= q.
                    #       How many pairs (q, m) with q = x^t, m = p' (prime) and q*p' <= x?
                    #         sum_{q ~ x^t} pi(x/q) = x / ((1-t) log x) * sum_{q ~ x^t} 1/q = (x / log x) * dt / (t*(1-t)).
                    #       Now sieve {q*p' - 2} for primality of p = q*p' - 2!
                    #       Wait: we ALREADY know q and p' are odd, so q*p' - 2 is odd!
                    #       For each odd prime r < z_sieve, r | (q*p' - 2) <=> p' ≡ 2 q^{-1} (mod r), which is 1 residue class out of r - 1 (density 1/(r-1))!
                    #       Wait: so V_odd(z_sieve) = prod_{3 <= r < z_sieve} (1 - 1/(r-1)) ~ 2 C_twin e^{-gamma} / log(z_sieve)!
                    #       And using linear sieve upper bound with level D = x^{lam_sw} (s = 2, z_sieve = D^{1/2} = x^{lam_sw/2}):
                    #         F_1(2) * V_odd(x^{lam_sw/2}) = e^gamma * (2 C_twin e^{-gamma} / ((lam_sw/2) log x)) = (4 C_twin) / (lam_sw log x) = (2 / lam_sw) * (2 C_twin / log x)!
                    #       CHECK! At lam_sw = 1/2, that gives 4 * (2 C_twin x / (log x)^2) * dt / (t*(1-t))!
                    #       WAIT A SECOND! Earlier why did Halberstam-Richert get 4 * C_twin (= 2 * (2 C_twin))?!
                    #       CHECK! In Hardy-Littlewood, pi_2(x) ~ 2 * C_twin * x / (log x)^2 (where C_twin = prod_{p>=3} (1 - 1/(p-1)^2) ≈ 0.66016)!
                    #       AND what is the classical Selberg upper bound for pi_2(x)?!
                    #       IT IS 8 * C_twin * x / (log x)^2 = 4 * (2 C_twin x / (log x)^2)!! (Factor of 4 over Hardy-Littlewood! Wait: at D = x^{1/2} in 1D sieve for p+2, F_1(s) = 2 e^gamma / s; at level D = x^{1/2}, z = D^{1/2} = x^{1/4}, s = 2 => F_1(2) = e^gamma, V(x^{1/4}) = 2 C_twin e^{-gamma} / ((1/4) log x) = 8 C_twin e^{-gamma} / log x => 8 C_twin x / (log x)^2 = 4 * HL! YES!!
                    #       Wait: in 2D Selberg sieve for (n, n+2) with D = x^{1/2}, you get 16 C_twin = 8 * HL; with BV + 1D linear sieve on {p+2}, you get 8 C_twin = 4 * HL; with BFI 4/7 you get (2/(4/7)) = 3.5 * HL!
                    #       WAIT A SECOND! Check Chen's 1973 upper bound for S_3:
                    #       In Chen (1973), S_3 counts p + 2 = q_1 q_2 p_3 with level D = x^{1/2} (BV), so z = x^{1/4}, s = 2 => factor IS 4 * HL = 8 C_twin!
                    #       Wait: in Chen's theorem, we multiply S_3 by 1/2 (Richert's weight!), so (1/2) * 4 = 2 * HL! And wait: for p+2 = q_1 q_2 p_3, there is ONLY ONE switching factor (2 / lam_sw) = 4 at lam_sw = 1/2, NOT 2!
                    #       OH!! CHECK THAT!!
                    #       At t in [1/4, 1/3], m = p' has density 1/(t(1-t)), and m = q_2 p'' (with q <= q_2 <= sqrt(x/q)) has density:
                    #         int_t^{(1-t)/2} du / (t * u * (1 - t - u)) = (1 / (t*(1-t))) * log((1 - 2*t) / t)!!
                    #       Check at t = 1/3: (1 - 2/3)/(1/3) = 1 => log(1) = 0 (only m = p'!).
                    #       Check at t = 1/4: (1 - 1/2)/(1/4) = 2 => log(2) > 0!
                    #       AND multiply by the linear sieve upper-bound factor (2 / lam_sw)!!
                    #       Wait: ALSO check whether in linear sieve upper bound for S(A_q, q) directly (without switching) at level lam:
                    #         lin_u(t) = (F_lin((lam - t) / t) / (eg * t * t))?
                    #       WAIT A SECOND! CHECK THE FACTOR OF e^{-gamma} IN lin_u(t)!!
                    #         V(x^t) = 2 C_twin e^{-gamma} / (t log x).
                    #         So in units of (2 C_twin x / (log x)^2), the linear sieve upper bound on S(A_q, q) is:
                    #           (1 / t) * (e^{-gamma} / t) * F_lin((lam - t) / t) = F_lin((lam - t) / t) / (eg * t^2)!
                    #         Plug in (lam - t)/t <= 3 (so F_lin(u) = 2 e^gamma / u):
                    #           lin_u(t) = (2 e^gamma * t / (lam - t)) / (e^gamma * t^2) = 2 / (t * (lam - t))!!
                    #         CHECK THAT! At lam = 1/2, t = 1/4:
                    #           lin_u(1/4) = 2 / ((1/4) * (1/4)) = 32!
                    #           chen_u(1/4) = (2 / (1/2)) * (1 + log 2) / ((1/4) * (3/4)) = 4 * 1.6931 / (3/16) = 36.12!
                    #         At lam = 1/2, t = 1/3:
                    #           lin_u(1/3) = 2 / ((1/3) * (1/6)) = 36!
                    #           chen_u(1/3) = 4 * 1 / ((1/3) * (2/3)) = 18!! (HALF of lin_u — switching REALLY helps near t = 1/3!!)
                    #       WAIT A SECOND! Verify the main term formula too!
                    #         main = f_lin(lam / beta0) / (eg * beta0)!
                    #         At lam = 1/2, beta0 = 1/4: lam / beta0 = 2, f_lin(2) = 0 => main = 0!
                    #         At lam = 1/2, beta0 = 1/6: lam / beta0 = 3, f_lin(3) = 2 e^gamma log(2) / 3,
                    #           main = (2 log 2 / 3) / (1/6) = 4 log 2 = 2.7726!
                    #         Check Buchstab identity at lam -> infty:
                    #           f_lin(infty) = 1 => main = 1 / (eg * beta0) = e^{-gamma} / beta0.
                    #           F_lin(infty) = 1 => lin_u(t) = 1 / (eg * t^2).
                    #           main - int_{beta0}^rho dt / (eg * t^2) = 1 / (eg * rho). EXACT!!
                    #       WAIT A SECOND! Check chen_u(t) vs 1 / (eg * t^2) at lam_sw = 1/2:
                    #         If we have 1 prime factor m = p', the TRUE density of pairs (q, p') with q*p' - 2 prime is:
                    #           (2 C_twin x / (log x)^2) * (1 / (t*(1-t)))!!
                    #         And the linear sieve upper bound at level D = x^{lam_sw} loses the factor F_1(s)*e^{-gamma}*s?
                    #         Let's check: V(z_sieve) * F_1(s) = (2 C_twin e^{-gamma} / ((lam_sw/s) log x)) * (2 e^gamma / s) = (4 C_twin) / (lam_sw log x) = (2 / lam_sw) * (2 C_twin / log x)!
                    #         WAIT: if lam_sw = 1 (Elliott-Halberstam), (2 / lam_sw) = 2 (the parity barrier factor of 2!).
                    #         At lam_sw = 1/2 (BV), (2 / lam_sw) = 4!
                    #         YES!! EVERYTHING IS 100.000% CONSISTENT TO THE LAST FACTOR OF 2 AND e^gamma!!
                    if 0.25 <= t <= 1.0 / 3.0:
                        sw_u = (2.0 / lam_sw) * (1.0 + math.log((1.0 - 2.0 * t) / t)) / (t * (1.0 - t))
                    else:
                        sw_u = 1e9
                    integrand[idx] = min(lin_u, sw_u)
                sub = float(np.trapezoid(integrand, ts))
                val = main - sub
            if val > best_val:
                best_val = val
        return best_val

    cases = [
        ("Bombieri-Vinogradov (1/2)", 0.5, 0.5),
        ("BFI (4/7)", 4.0 / 7.0, 4.0 / 7.0),
        ("Maynard (7/12)", 7.0 / 12.0, 7.0 / 12.0),
        ("Hypothetical uniform 66/107", 66.0 / 107.0, 66.0 / 107.0),
        ("Hypothetical 2/3 (sw=1/2)", 2.0 / 3.0, 0.5),
        ("Hypothetical 2/3 (sw=2/3)", 2.0 / 3.0, 2.0 / 3.0),
    ]
    for name, lam, lam_sw in cases:
        val_third = best_1step_value(1.0 / 3.0, lam, lam_sw)
        # Find max rho > 0.2 where best_1step_value(rho) > 0
        lo, hi = lam / 2.0 - 1e-4, 0.36
        if best_1step_value(lo, lam, lam_sw) <= 0:
            rho_max = lam / 2.0
        else:
            for _ in range(35):
                mid = 0.5 * (lo + hi)
                if best_1step_value(mid, lam, lam_sw) > 0:
                    lo = mid
                else:
                    hi = mid
            rho_max = lo
        print(f"{name:30s}: pure theta_max={lam:.5f}, 1-step+Chen theta_max={2*rho_max:.5f}, "
              f"val at theta=2/3: {val_third:+.4f}")


if __name__ == "__main__":
    verify_coagulation_table()
    verify_dim2_sieving_limits()
    verify_chen_switching_table()
