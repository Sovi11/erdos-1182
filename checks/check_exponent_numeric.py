"""Independent numerical estimate of max Psi_d over P_gamma (not using repo code).
T_d(u) computed by convex duality (min over lambda), Psi_d = -(d-1) H(u) + d/2 ln d + T_d(u)."""
import numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(0)
def T(u, d):
    f = lambda L: d*L@u + 0.5*np.exp(-1-2*L).sum() + sum(np.exp(-1-L[i]-L[(i+2)%5]) for i in range(5))
    best = min((minimize(f, rng.normal(0,1,5), method='BFGS') for _ in range(3)), key=lambda r: r.fun)
    return best.fun
def Psi(u, d):
    u = np.clip(u, 1e-15, None); H = -(u*np.log(u)).sum()
    return -(d-1)*H + d/2*np.log(d) + T(u, d)
def maxpsi(d, gam, starts=40):
    cons = [{'type':'eq','fun':lambda u: u.sum()-1}]
    best = (-1e9, None)
    for _ in range(starts):
        x0 = rng.dirichlet(np.ones(5)); x0 = np.minimum(x0, gam); x0 /= x0.sum()
        r = minimize(lambda u: -Psi(u, d), x0, bounds=[(1e-9, gam)]*5, constraints=cons, method='SLSQP')
        if r.success and -r.fun > best[0]: best = (-r.fun, r.x)
    return best
for d, gam in [(11, 0.401), (10, 0.4), (12, 0.401)]:
    v, x = maxpsi(d, gam)
    print(f"d={d} gamma={gam}: max Psi ~ {v:+.4f} at u={np.round(np.sort(x)[::-1],3)}")
