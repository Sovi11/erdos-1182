"""Faster first-moment computation for random d-regular graphs versus blow-ups of a triangle-free base graph M.

Exponent (see firstmoment.py for the derivation):
    Psi_d(u) = -(d-1) H(u) + (d/2) ln d + T_d(u),
    T_d(u)   = max_x [ -sum_i x_ii ln(2 x_ii) - sum_{i<j non-adjacent in M} x_ij ln x_ij ]
               subject to 2 x_ii + sum_j x_ij = d u_i.
At the optimum 2 x_ii = mu_i^2 and x_ij = mu_i mu_j with mu_i (mu_i + sum_{j non-adj} mu_j) = d u_i, and by the
envelope theorem  dT/du_i = -d (ln mu_i + 1/2),  so
    dPsi/du_i = (d-1)(ln u_i + 1) - d ln mu_i - d/2.
If max_u Psi_d(u) < 0 over {sum u = 1, 0 <= u_i <= w_i}, a random d-regular graph on n vertices a.a.s. has no
assignment into the classes of M[w n], hence is not K3-good, hence F(n) <= dn/2 - 1 for large n.

    python fm2.py
"""
import itertools, math, sys, time
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
import numpy as np
import networkx as nx
from scipy.optimize import minimize


class Model:
    def __init__(self, M, w):
        self.t = M.number_of_nodes()
        self.w = np.asarray(w, float)
        A = np.ones((self.t, self.t)) - nx.to_numpy_array(M, nodelist=range(self.t)) - np.eye(self.t)
        self.NA = A                                             # NA[i, j] = 1 iff i != j and i, j non-adjacent in M

    def solve_mu(self, u, d, iters=5000, tol=1e-14):
        mu = np.sqrt(d * np.maximum(u, 0.0))
        for _ in range(iters):
            s = self.NA @ mu
            new = 0.5 * (-s + np.sqrt(s * s + 4.0 * d * np.maximum(u, 0.0)))
            if np.max(np.abs(new - mu)) < tol:
                mu = new
                break
            mu = 0.5 * mu + 0.5 * new
        return mu

    def psi(self, u, d, grad=False):
        u = np.maximum(np.asarray(u, float), 0.0)
        mu = self.solve_mu(u, d)
        pos = u > 1e-300
        H = -np.sum(u[pos] * np.log(u[pos]))
        xii = 0.5 * mu * mu
        T = -np.sum(xii[xii > 0] * np.log(2.0 * xii[xii > 0]))
        X = np.triu(np.outer(mu, mu) * self.NA, 1)
        T -= np.sum(X[X > 0] * np.log(X[X > 0]))
        val = -(d - 1.0) * H + 0.5 * d * math.log(d) + T
        if not grad:
            return val
        uu = np.maximum(u, 1e-12)
        mm = np.maximum(mu, 1e-12)
        g = (d - 1.0) * (np.log(uu) + 1.0) - d * np.log(mm) - 0.5 * d
        return val, g

    def starts(self, rng, how_many):
        t, w = self.t, self.w
        out = []
        for _ in range(how_many):
            order = rng.permutation(t)                          # greedy fills: several classes full, the rest spread
            v = np.zeros(t)
            left = 1.0
            full = rng.integers(1, min(t, 4))
            for i in order[:full]:
                take = min(w[i], left)
                v[i] = take
                left -= take
            if left > 1e-12:
                rest = order[full:]
                share = rng.dirichlet(np.ones(len(rest)) * rng.choice([0.3, 1.0, 3.0])) * left
                v[rest] = np.minimum(share, w[rest])
            for _ in range(100):
                gap = 1.0 - v.sum()
                if gap < 1e-12:
                    break
                room = w - v
                v = v + room * min(1.0, gap / max(room.sum(), 1e-15))
            if abs(v.sum() - 1.0) < 1e-9:
                out.append(v)
        return out

    def worst(self, d, n_starts=60, seed=0):
        rng = np.random.default_rng(seed)
        best_val, best_u = -1e300, None
        cons = [{"type": "eq", "fun": lambda v: v.sum() - 1.0, "jac": lambda v: np.ones_like(v)}]
        bounds = [(1e-9, float(self.w[i])) for i in range(self.t)]
        for v0 in self.starts(rng, n_starts):
            v0 = np.clip(v0, 1e-9, self.w)
            v0 = v0 / v0.sum()
            def f(v):
                val, g = self.psi(v, d, grad=True)
                return -val, -g
            try:
                r = minimize(f, v0, jac=True, method="SLSQP", bounds=bounds, constraints=cons, options=dict(maxiter=300, ftol=1e-13))
            except Exception:
                continue
            v = np.clip(r.x, 0.0, self.w)
            if abs(v.sum() - 1.0) < 1e-6:
                val = self.psi(v, d)
                if val > best_val:
                    best_val, best_u = val, v
        return best_val, best_u


def alpha_weight(M, w):
    """max total weight of an independent set of M: must be < 1, else some assignment has no forbidden pair."""
    best = 0.0
    for S in nx.find_cliques(nx.complement(M)):
        best = max(best, sum(w[i] for i in S))
    return best


if __name__ == "__main__":
    zoo = {"C5": nx.cycle_graph(5),
           "And3 = Moebius ladder (8)": nx.circulant_graph(8, [1, 4]),
           "And4 (11)": nx.circulant_graph(11, [1, 4]),
           "And5 (14)": nx.circulant_graph(14, [1, 4, 7]),
           "And6 (17)": nx.circulant_graph(17, [1, 4, 7]),
           "C7": nx.cycle_graph(7),
           "Petersen": nx.petersen_graph(),
           "C13(1,5)": nx.circulant_graph(13, [1, 5]),
           "Clebsch (16)": nx.Graph([(a, b) for a in range(16) for b in range(a + 1, 16) if bin(a ^ b).count("1") in (1, 4)])}
    for name, M in zoo.items():
        t0 = time.perf_counter()
        t = M.number_of_nodes()
        assert sum(nx.triangles(M).values()) == 0
        w = np.full(t, 2.0 / t)
        aw = alpha_weight(M, w)
        if aw >= 1.0 - 1e-12:
            print(f"{name:<28} uniform parts {2.0 / t:.4f}: independent classes hold {aw:.3f} >= 1, useless as a witness")
            continue
        mod = Model(M, w)
        line = []
        first = None
        for d in range(6, 17):
            val, u = mod.worst(float(d))
            line.append(f"d={d}: {val:+.4f}")
            if val < 0 and first is None:
                first = (d, u)
            if first is not None and d >= first[0] + 1:
                break
        print(f"{name:<28} parts {2.0 / t:.4f} (indep. classes hold {aw:.3f}):  " + "  ".join(line))
        if first:
            print(f"{'':<28} first-moment works from d = {first[0]}  ->  F(n) <= {first[0] / 2:.1f} n ;  worst u at that d = {np.round(first[1], 3)}   [{time.perf_counter() - t0:.0f}s]")
