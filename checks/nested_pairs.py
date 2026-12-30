# /// script
# requires-python = ">=3.10"
# dependencies = []
# ///
"""Finite check for paper/erdos-585.tex, Theorem 2(b): random nested edge-disjoint pairs C1, C2
(including equal vertex sets) in small level graphs satisfy the identity for sum(m_i - t_i) and
the per-level inequalities used in the proof.

Run: uv run checks/nested_pairs.py
"""
import random
rng=random.Random(7)
def cyc(adj,allowed,L,budget=4000):
    vs=[v for v in allowed if v[0]=='A']
    if not vs: return None
    st=rng.choice(vs); path=[st]; on={st}; cnt=0
    def go():
        nonlocal cnt
        cnt+=1
        if cnt>budget: return None
        nb=list(adj[path[-1]]); rng.shuffle(nb)
        for w in nb:
            if w==st and len(path)==L: return path[:]
            if w in on or w not in allowed or len(path)>=L: continue
            path.append(w); on.add(w); r=go()
            if r: return r
            path.pop(); on.discard(w)
        return None
    return go()
E=lambda c:{frozenset(p) for p in zip(c,c[1:]+c[:1])}
nested=same=0
for it in range(20000):
    n=rng.randint(4,9); Bs=[rng.randint(1,4) for _ in range(rng.randint(4,7))]
    adj={}
    for a in range(n):
        for i,b in enumerate(Bs):
            w=('B',i,rng.randrange(b)); adj.setdefault(('A',a),set()).add(w); adj.setdefault(w,set()).add(('A',a))
    L2=2*rng.randint(3,n); c2=cyc(adj,set(adj),L2)
    if not c2: continue
    e2=E(c2)
    for e in e2:
        p,q=tuple(e); adj[p].discard(q); adj[q].discard(p)
    c1=cyc(adj,set(c2),2*rng.randint(2,L2//2))
    if not c1: continue
    e1=E(c1); assert not e1&e2 and set(c1)<=set(c2)
    nested+=1; same+=len(c1)==len(c2)
    s1,s2=len(c1)//2,len(c2)//2; k=len(Bs); m=[0]*k; mu=[0]*k
    t=[sum(v[0]=='B' and v[1]==i for v in c2) for i in range(k)]
    for h,es in enumerate((e1,e2)):
        for e in es:
            b=[v for v in e if v[0]=='B'][0]; m[b[1]]+=1
            if h==0: mu[b[1]]+=1
    assert sum(m)-sum(t)==s2+2*s1
    for i in range(k):
        assert 2*t[i]<=m[i]<=s2 and mu[i]<=s1 and 2*(m[i]-t[i])<=mu[i]+m[i]<=s1+s2 and 4*t[i]>=m[i]
print("nested",nested,"same",same)
