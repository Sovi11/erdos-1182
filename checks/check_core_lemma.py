"""Brute force over all labelled graphs on l <= 7 vertices: check BEFRS Lemma 1.4 (l <= 5k) and the repaired
version with 'no pendant triangle'. Independent of the repo code."""
import itertools, sys
def check(l):
    pairs=list(itertools.combinations(range(l),2)); m=len(pairs)
    viol=viol_rep=n_ok=0; ex=None
    for mask in range(1<<m):
        e=bin(mask).count('1'); k=e-l
        if k<1: continue
        adj=[set() for _ in range(l)]
        for i,(a,b) in enumerate(pairs):
            if mask>>i&1: adj[a].add(b); adj[b].add(a)
        if any(len(s)<2 for s in adj): continue            # no isolated / degree-1
        seen={0}; st=[0]
        while st:
            v=st.pop()
            for w in adj[v]:
                if w not in seen: seen.add(w); st.append(w)
        if len(seen)<l: continue                            # connected
        deg=[len(s) for s in adj]
        susp=False                                          # suspended path x0 x1 x2 x3, x1,x2 deg 2, all distinct
        for x1 in range(l):
            if deg[x1]!=2: continue
            for x2 in adj[x1]:
                if deg[x2]!=2: continue
                for x0 in adj[x1]-{x2}:
                    for x3 in adj[x2]-{x1}:
                        if len({x0,x1,x2,x3})==4: susp=True
        if susp: continue
        n_ok+=1
        pend=any(deg[a]==2 and deg[b]==2 and b in adj[a] and (adj[a]-{b})==(adj[b]-{a}) for a in range(l) for b in adj[a])
        if l>5*k:
            viol+=1; ex=ex or (l,k,mask)
            if not pend: viol_rep+=1
    return n_ok,viol,viol_rep,ex
for l in range(3,8):
    print(l, check(l)); sys.stdout.flush()
