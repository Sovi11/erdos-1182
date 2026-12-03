"""(1) C13(1,5) vs the balanced C5 blow-up (parts 5,5,5,5,5): is there an assignment?
   (2) Sanity check of the exponent: with NO forbidden pairs, max over x of Phi_d(u,x) should be 0 (probability 1),
       i.e. Psi_d(u) = H(u)."""
import itertools, math
import numpy as np
from scipy.optimize import minimize

def has_assignment(n, adj, caps, forbid=(1,4)):
    order=[0]; seen={0}
    for v in order:
        for w in sorted(adj[v]):
            if w not in seen: seen.add(w); order.append(w)
    c={}; load=[0]*5
    def rec(i):
        if i==n: return True
        v=order[i]
        for b in range(5):
            if load[b]>=caps[b]: continue
            if any(w in c and (c[w]-b)%5 in forbid for w in adj[v]): continue
            c[v]=b; load[b]+=1
            if rec(i+1): return True
            del c[v]; load[b]-=1
        return False
    return rec(0)
n=13; adj={v:{(v+s)%n for s in (1,-1,5,-5)} for v in range(n)}
print("C13(1,5): edges", sum(len(a) for a in adj.values())//2, "| assignment into C5[5,5,5,5,5] exists:", has_assignment(n,adj,(5,)*5))

# (2) unconstrained: all 15 pair types allowed
def maxPhi(u,d):
    I=[(i,j) for i in range(5) for j in range(i,5)]
    def negobj(x):
        x=np.maximum(x,1e-300)
        s=0.0
        for (i,j),v in zip(I,x):
            s += v*math.log(2*v) if i==j else v*math.log(v)
        return s - (d*sum(ui*math.log(ui) for ui in u) + d/2*math.log(d))   # = -Phi
    cons=[{'type':'eq','fun':(lambda x,k=k: sum((2 if (i==j) else 1)*v for (i,j),v in zip(I,x) if k in (i,j)) - d*u[k])} for k in range(5)]
    x0=np.array([d*u[i]*u[j]/2 if i==j else d*u[i]*u[j] for i,j in I])
    r=minimize(negobj,x0,constraints=cons,bounds=[(1e-12,None)]*len(I),method='SLSQP',options={'ftol':1e-14,'maxiter':500})
    return -r.fun
rng=np.random.default_rng(1)
for _ in range(4):
    u=rng.dirichlet(np.ones(5)); d=int(rng.integers(3,12))
    print(f"d={d} u={np.round(u,3)}  max_x Phi = {maxPhi(u,d):+.2e}")
