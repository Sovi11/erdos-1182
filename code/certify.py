"""Rigorous certificate that the first-moment exponent is negative (random d-regular graph vs the C5 blow-up).

Claim certified:  Psi_d(u) <= -delta  for every u in  P_c = { u in R^5 : sum u = 1, 0 <= u_i <= c }.

    Psi_d(u) = (d-1) sum u_i ln u_i + (d/2) ln d + T_d(u)
    T_d(u)   = max { -sum x_ii ln(2 x_ii) - sum_{allowed i<j} x_ij ln x_ij :  2 x_ii + sum_j x_ij = d u_i,  x >= 0 }
    allowed pairs = pairs of classes that are NOT adjacent in C5.

Weak duality: for EVERY lambda in R^5,
    T_d(u) <= d sum lambda_i u_i + (1/2) sum_i exp(-1 - 2 lambda_i) + sum_{allowed i<j} exp(-1 - lambda_i - lambda_j).
(Add lambda_i (d u_i - 2 x_ii - sum_j x_ij) = 0 to the objective and maximise each x separately over x >= 0.)
So on a region R = { l <= u <= r, sum u = 1 } and for any fixed lambda,
    Psi_d(u) <= B(u) := (d-1) sum u_i ln u_i + d lambda.u + const(lambda),
and B is CONVEX in u, so its maximum over the polytope R is attained at a vertex of R. The vertices of R are the
points with all but one coordinate at a bound. Branch and bound: pick lambda optimal for the centre of R, evaluate B at
the vertices, accept if the maximum is <= -delta, otherwise bisect the longest side. Only exp and log are evaluated;
the accepted margin delta (>= 0.01) is ten orders of magnitude above double-precision rounding error.

c is taken slightly ABOVE 0.4 because the real part sizes are ceil((2n-1)/5) <= 0.4 n + 1.

    python certify.py 11 0.401 0.02
"""
import itertools, math, sys, time
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
import numpy as np

T5 = 5
ALLOWED = [(i, j) for i, j in itertools.combinations(range(T5), 2) if (j - i) % 5 in (2, 3)]
NA = np.zeros((T5, T5))
for i, j in ALLOWED:
    NA[i, j] = NA[j, i] = 1.0
SIGNS = np.array(list(itertools.product([0, 1], repeat=T5 - 1)))          # 16 x 4 choices of lower/upper bound


def solve_mu(u, d, iters=4000, tol=1e-13):
    mu = np.sqrt(d * u)
    for _ in range(iters):
        s = NA @ mu
        new = 0.5 * (-s + np.sqrt(s * s + 4.0 * d * u))
        if np.max(np.abs(new - mu)) < tol:
            return new
        mu = 0.5 * (mu + new)
    return mu


def xlogx(v):
    out = np.zeros_like(v)
    pos = v > 0
    out[pos] = v[pos] * np.log(v[pos])
    return out


def region_bound(l, r, d, eps=0.0):
    """Upper bound for Psi_d over {l <= u <= r, sum u = 1}; returns None if the region is empty."""
    sl, sr = l.sum(), r.sum()
    if sl > 1.0 or sr < 1.0:
        return None
    width = r - l
    theta = 0.5 if sr == sl else (1.0 - sl) / (sr - sl)
    centre = l + width * theta
    live = r > 0                                                  # classes that can receive any vertex at all
    uc = np.where(live, np.maximum(centre, 1e-9), 0.0)
    mu = solve_mu(np.where(live, uc, 0.0), d)
    lam = np.where(live, -(np.log(np.maximum(mu, 1e-300)) + 0.5), 0.0)
    const = 0.5 * d * math.log(d)
    for i in range(T5):
        if live[i]:
            const += 0.5 * math.exp(-1.0 - 2.0 * lam[i])
    for i, j in ALLOWED:
        if live[i] and live[j]:
            const += math.exp(-1.0 - lam[i] - lam[j])
    best = -1e300
    for j in range(T5):                                           # coordinate j is the free one
        others = [i for i in range(T5) if i != j]
        V = np.where(SIGNS == 1, r[others], l[others])            # 16 x 4
        uj = 1.0 - V.sum(axis=1)
        ok = (uj >= l[j] - 1e-15) & (uj <= r[j] + 1e-15)
        if not ok.any():
            continue
        U = np.zeros((int(ok.sum()), T5))
        U[:, others] = V[ok]
        U[:, j] = np.clip(uj[ok], l[j], r[j])
        vals = (d - 1.0) * xlogx(U).sum(axis=1) + d * (U * lam).sum(axis=1) + const
        best = max(best, float(vals.max()))
    if eps > 0.0:                                                 # extra eps*n independent random edges
        # P(no forbidden extra edge) <= (1 - phi)^(eps n), phi >= 2 sum u_i u_{i+1} >= 2 sum l_i l_{i+1} on the region
        phi_min = 2.0 * sum(l[i] * l[(i + 1) % T5] for i in range(T5))
        best += eps * math.log(max(1e-300, 1.0 - phi_min))
    return best


def certify(d, cap, delta, eps=0.0, max_regions=5_000_000, report=200_000):
    t0 = time.perf_counter()
    stack = [(np.zeros(T5), np.full(T5, cap))]
    done = worst = 0
    worst = -1e300
    smallest = 1.0
    while stack:
        l, r = stack.pop()
        b = region_bound(l, r, d, eps)
        if b is None:
            continue
        if b <= -delta:
            done += 1
            worst = max(worst, b)
            if done % report == 0:
                print(f"   ... {done} regions certified, stack {len(stack)}, smallest side {smallest:.2e}, {time.perf_counter() - t0:.0f}s")
            continue
        k = int(np.argmax(r - l))
        side = r[k] - l[k]
        smallest = min(smallest, side)
        if side < 1e-7 or done > max_regions:
            return False, dict(regions=done, reason="could not certify region", l=l.tolist(), r=r.tolist(), bound=b)
        mid = 0.5 * (l[k] + r[k])
        r1 = r.copy(); r1[k] = mid
        l2 = l.copy(); l2[k] = mid
        stack.append((l, r1))
        stack.append((l2, r))
    return True, dict(regions=done, worst_bound=worst, smallest_side=smallest, seconds=time.perf_counter() - t0)


if __name__ == "__main__":
    d = float(sys.argv[1]) if len(sys.argv) > 1 else 11.0
    cap = float(sys.argv[2]) if len(sys.argv) > 2 else 0.401
    delta = float(sys.argv[3]) if len(sys.argv) > 3 else 0.02
    eps = float(sys.argv[4]) if len(sys.argv) > 4 else 0.0
    extra = f" plus {eps} n independent random edges" if eps else ""
    print(f"certifying  exponent <= -{delta}  on  {{sum u = 1, 0 <= u_i <= {cap}}}  (C5 blow-up, random {d:g}-regular graph{extra})")
    ok, info = certify(d, cap, delta, eps)
    print("CERTIFIED" if ok else "FAILED", info)
