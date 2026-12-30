# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy","scipy","networkx"]
# ///
"""Finite checks for paper/erdos-585.tex. They do not test the asymptotic statements.

1. the constants gamma_r; 2. the union bound of the random lemma on tiny instances;
3. the linear programs behind Theorem 1 and Theorem 2(b); 4. the counting identities of
Theorem 2 on random pairs of edge-disjoint cycles.

Run: uv run checks/constants_and_finite_steps.py
"""
import itertools, math, random
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog, brentq
import networkx as nx

# 1. constants
def u(r): return brentq(lambda x: sum(x**i for i in range(r))-r*(r-2)/(r-1),1e-9,1-1e-12,xtol=1e-15)
for r in (3,4,6,8,20,100,1000):
    g=1/math.log(1/u(r)); print(r,round(u(r),6),round(g,5),"g/r^2",round(g/r**2,5),"alpha>=2/(r-1)^2:",1/g>=2/(r-1)**2-1e-12)

# 2. exact union-bound check on tiny instances: for every threshold weight vector, compare P(event) to exact
#    expectation sum and to the closed-form bound used in the proof (before simplification)
def subsets(l):
    for k in range(len(l)+1): yield from itertools.combinations(l,k)
def tiny(n,Bs,r,s,w,thr):
    # event: exists S,|S|=s, E' subset S x I, degrees<=r, each used B vertex used >=2, sum w_i(m_i-t_i)>thr*s
    I=range(len(Bs)); A=range(n)
    per_a=[c for c in subsets(list(I)) if len(c)<=r]
    # event probability
    cnt=0; tot=0
    allb=list(itertools.product(*[range(b) for _ in A for b in Bs]))
    def viol(beta):
        for S in itertools.combinations(A,s):
            for ch in itertools.product(per_a,repeat=s):
                if not any(ch): continue
                val=0; ok=True
                for i in I:
                    use=[beta[a*len(Bs)+i] for a,c in zip(S,ch) if i in c]
                    if any(use.count(x)<2 for x in use): ok=False;break
                    val+=w[i]*(len(use)-len(set(use)))
                if ok and val>thr*s: return True
        return False
    for beta in allb:
        tot+=1; cnt+=viol(beta)
    p=cnt/tot
    # proof's sum: over S, E', T vectors
    ex=0.0; ex2=0.0
    for ch in itertools.product(per_a,repeat=s):
        m=[sum(i in c for c in ch) for i in I]
        for t in itertools.product(*[range(0 if mi==0 else 1, mi//2+1) for mi in m]):
            if any((mi==0)!=(ti==0) for mi,ti in zip(m,t)): continue
            if sum(w[i]*(m[i]-t[i]) for i in I)<=thr*s: continue
            v=1.0;v2=1.0
            for i in I:
                if t[i]>Bs[i]: v=0;break
                if t[i]:
                    v*=math.comb(Bs[i],t[i])*(t[i]/Bs[i])**m[i]
                    v2*=math.exp(t[i])*(t[i]/Bs[i])**(m[i]-t[i])
            if v==0: continue
            ex+=v; ex2+=v2
    S=math.comb(n,s); return p,ex*S,ex2*(math.e*n/s)**s
for args in [(4,[3,2],2,2,[.5,.2],.2),(4,[3,2],2,3,[1,.5],.3),(4,[4,2],2,4,[1,.3],.6),(3,[3,2,2],3,3,[1,.6,.2],.5)]:
    p,e1,e2=tiny(*args); print("tiny",args,"P=",round(p,5),"E=",round(e1,4),"bound=",round(e2,3)); assert p<=e1+1e-9<=e2+1e-9

# 3. LPs. Theorem 1: max sum u^q m_q, 0<=m<=1, sum<=r equals 1+..+u^(r-1)
for r,uu in ((3,.3),(4,.7),(6,.9)):
    Q=40; c=-np.array([uu**q for q in range(Q)])
    res=linprog(c,A_ub=[np.ones(Q)],b_ub=[r],bounds=[(0,1)]*Q); print("LP1",r,-res.fun,sum(uu**i for i in range(r)))
# Theorem 2(b): max s1 with s2=1; vars s1,mu1,mu2,t ; 2s1<=mu1+mu2-t; t>=mu2/2; t>=(mu1+mu2)/4; mu1<=s1; mu1+mu2<=1
res=linprog([-1,0,0,0],A_ub=[[2,-1,-1,1],[0,0,.5,-1],[0,.25,.25,-1],[-1,1,0,0],[0,1,1,0]],b_ub=[0,0,0,0,1],bounds=[(0,None)]*4); print("LP2b max s1/s2",-res.fun)

# 4. identity (7) and (1) on random level graphs
rng=random.Random(1)
def rand_cycle(G,tries=60):
    for _ in range(tries):
        v=rng.choice(list(G)); path=[v]; pos={v:0}; prev=None
        while True:
            nb=[w for w in G[path[-1]] if w!=prev]
            if not nb: break
            w=rng.choice(nb); 
            if w in pos:
                c=path[pos[w]:]
                if len(c)>=4: return c
                break
            prev=path[-1]; pos[w]=len(path); path.append(w)
    return None
done=0; nested=0; same=0; mx=0
for it in range(6000):
    n=rng.randint(4,14); Bs=[rng.randint(1,max(1,n//(2**i))+1) for i in range(rng.randint(3,6))]
    G=nx.Graph()
    for a in range(n):
        for i,b in enumerate(Bs): G.add_edge(('A',a),('B',i,rng.randrange(b)))
    c1=rand_cycle(G)
    if not c1: continue
    e1={frozenset(p) for p in zip(c1,c1[1:]+c1[:1])}
    H=G.copy(); H.remove_edges_from([tuple(e) for e in e1])
    c2=rand_cycle(H)
    if not c2: continue
    e2={frozenset(p) for p in zip(c2,c2[1:]+c2[:1])}
    assert not e1&e2
    if len(c1)>len(c2): c1,c2,e1,e2=c2,c1,e2,e1
    V1,V2=set(c1),set(c2); S={v for v in V1|V2 if v[0]=='A'}; T=(V1|V2)-S
    k=len(Bs); m=[0]*k; t=[sum(v[1]==i for v in T) for i in range(k)]; mu=[[0]*k,[0]*k]
    for h,es in enumerate((e1,e2)):
        for e in es:
            b=[v for v in e if v[0]=='B'][0]; m[b[1]]+=1; mu[h][b[1]]+=1
    s=len(S); x=len(V1&V2)
    assert sum(m)-sum(t)==s+x
    assert all(2*t[i]<=m[i]<=s and 4*t[i]>=m[i] for i in range(k)) and sum(m)<=4*s
    assert 2*s<=len(V1)+len(V2)
    if V1<=V2:
        nested+=1; same+=V1==V2
        s1,s2=len(V1)//2,len(V2)//2; assert x==2*s1 and s==s2
        for i in range(k):
            assert m[i]-t[i]<=mu[0][i]+mu[1][i]/2+1e-9 and mu[0][i]<=s1 and m[i]<=s2
            assert mu[0][i]+mu[1][i]/2<=(s1+s2)/2
    done+=1
print("pairs",done,"nested",nested,"same",same)
