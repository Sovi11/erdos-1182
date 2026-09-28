"""Replay of certify.py with every accepted bound evaluated in 100-digit decimal arithmetic.

certify.py decides in double precision. Here the region bounds l, r (binary floats) are converted EXACTLY to
Decimal, so the vertices of each region are enumerated exactly; the multipliers lambda come from double precision
(any lambda gives a valid bound, so their accuracy is irrelevant) and are also converted exactly; and the bound

    B(u) = (d-1) sum u_i ln u_i + d sum lambda_i u_i + (d/2) ln d
           + 1/2 sum_i exp(-1 - 2 lambda_i) + sum_i exp(-1 - lambda_i - lambda_{i+2})
           [ + eps ln(1 - 2 sum_i l_i l_{i+1}) ]

is evaluated with decimal's ln and exp, which are correctly rounded at the context precision (Python docs). With
fewer than 10^3 operations on quantities below 10^3, the total error is far below 10^-90; a region is accepted only
if  B + 10^-80 <= -delta.  The box is [0, cap]^5 with cap given as a decimal STRING converted to the next float
above it, so the certified polytope contains {sum u = 1, 0 <= u_i <= cap}.

    python certify_exact.py 11 0.401 0.05
    python certify_exact.py 10 0.4001 0.0005 0.03
"""
import itertools, math, sys, time
from decimal import Decimal, getcontext
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
import numpy as np
from certify import solve_mu, T5, ALLOWED, SIGNS

getcontext().prec = 100
D0, D1, DH = Decimal(0), Decimal(1), Decimal(1) / Decimal(2)
SLACK = Decimal(10) ** -80


def xlnx(v):
    return D0 if v == 0 else v * v.ln()


def exact_bound(l, r, d, eps):
    """Rigorous upper bound over {l <= u <= r, sum u = 1}; None if empty. l, r are float arrays."""
    L = [Decimal(float(v)) for v in l]
    R = [Decimal(float(v)) for v in r]
    if sum(L) > D1 or sum(R) < D1:
        return None
    sl, sr = float(l.sum()), float(r.sum())
    theta = 0.5 if sr == sl else min(1.0, max(0.0, (1.0 - sl) / (sr - sl)))
    centre = np.maximum(l + (r - l) * theta, 1e-9)
    mu = solve_mu(centre, float(d))
    lam = [Decimal(float(-(math.log(max(m, 1e-300)) + 0.5))) for m in mu]
    dd = Decimal(d)
    const = dd / 2 * dd.ln()
    for i in range(T5):
        const += DH * (-D1 - 2 * lam[i]).exp()
    for i, j in ALLOWED:
        const += (-D1 - lam[i] - lam[j]).exp()
    cache = {}
    def term(i, val):                                            # (d-1) u ln u + d lambda_i u
        key = (i, val)
        if key not in cache:
            cache[key] = (dd - 1) * xlnx(val) + dd * lam[i] * val
        return cache[key]
    best = None
    for j in range(T5):
        others = [i for i in range(T5) if i != j]
        for signs in SIGNS:
            vals = [R[i] if s else L[i] for i, s in zip(others, signs)]
            uj = D1 - sum(vals)
            if uj < L[j] or uj > R[j]:
                continue
            b = const + term(j, uj)
            for i, v in zip(others, vals):
                b += term(i, v)
            if best is None or b > best:
                best = b
    if best is None:
        return None
    if eps:
        phi_min = 2 * sum(L[i] * L[(i + 1) % T5] for i in range(T5))
        best += Decimal(eps) * (D1 - phi_min).ln()
    return best + SLACK


def certify(d, cap, delta, eps):
    t0 = time.perf_counter()
    stack = [(np.zeros(T5), np.full(T5, cap))]
    done, worst = 0, None
    Dd = Decimal(delta)
    while stack:
        l, r = stack.pop()
        b = exact_bound(l, r, d, eps)
        if b is None:
            continue
        if b <= -Dd:
            done += 1
            worst = b if worst is None or b > worst else worst
            if done % 5000 == 0:
                print(f"   ... {done} regions certified exactly, stack {len(stack)}, {time.perf_counter() - t0:.0f}s")
            continue
        k = int(np.argmax(r - l))
        if r[k] - l[k] < 1e-7:
            return False, dict(regions=done, l=l.tolist(), r=r.tolist(), bound=str(b)[:30])
        mid = 0.5 * (l[k] + r[k])
        r1 = r.copy(); r1[k] = mid
        l2 = l.copy(); l2[k] = mid
        stack.append((l, r1))
        stack.append((l2, r))
    return True, dict(regions=done, worst_bound=str(worst)[:24], seconds=round(time.perf_counter() - t0, 1))


if __name__ == "__main__":
    d = int(sys.argv[1])
    cap_str = sys.argv[2]
    delta = sys.argv[3]
    eps = sys.argv[4] if len(sys.argv) > 4 else None
    cap = float(cap_str)
    while Decimal(cap) < Decimal(cap_str):                       # make sure the float box contains the decimal cap
        cap = math.nextafter(cap, 1.0)
    extra = f" plus {eps} n independent random edges" if eps else ""
    print(f"exact replay: exponent <= -{delta} on {{sum u = 1, 0 <= u_i <= {cap_str}}}, random {d}-regular graph{extra}; decimal precision {getcontext().prec}")
    ok, info = certify(d, cap, delta, eps)
    print("CERTIFIED (exact arithmetic)" if ok else "FAILED", info)
