"""Reproducible directed-edge circuits. Run with OPENBLAS_NUM_THREADS=1 python3 bench.py."""
import numpy as np, math, csv, itertools as it
from pathlib import Path
out=Path(__file__).parent
rng=np.random.default_rng(20261230)
tol=1e-12
def gate(S,A): return (list(S),np.asarray(A,complex))
def apply(M,layer):
    used=set()
    for S,A in layer:
        assert len(S)==len(set(S))<=2 and not used.intersection(S)
        used.update(S)
        assert np.max(abs(A.conj().T@A-np.eye(len(S))))<1e-11
        M[S,:]=A@M[S,:]
def err(C,M):
    A=np.eye(len(M),dtype=complex)
    for layer in C: apply(A,layer)
    return np.linalg.norm(A-M,2)
def adj(C):return [[gate(S,A.conj().T) for S,A in layer] for layer in C[::-1]]
def giv(a,b):
    r=np.hypot(abs(a),abs(b))
    return np.array([[a.conjugate(),b.conjugate()],[-b,a]])/r
def sweep(U):
    d=len(U); A=U.copy(); C=[]
    for t in range(1,2*d-2):
        layer=[]
        for c in range(max(0,(t-d)//2),min(d,t)):
            r=2*c+d-t
            if c<r<d and abs(A[r,c])>tol:
                layer.append(gate([r-1,r],giv(A[r-1,c],A[r,c])))
        if layer:
            apply(A,layer); C.append(layer)
    phases=[gate([j],[[z/abs(z)]]) for j,z in enumerate(A.diagonal()) if abs(z-1)>tol]
    return ([phases] if phases else [])+adj(C)
def refl(x):return 2*np.outer(x,x.conj())-np.eye(len(x))
def tree(x):
    d=len(x)
    if d==1:return []
    A=x.reshape(-1,1).copy()
    live=list(range(d)); C=[]
    while len(live)>2:
        # Keep ceil(n/2) modes. Merge disjoint consecutive pairs.
        layer=[]
        for i,j in zip(live[::2],live[1::2]):
            if abs(A[j,0])>tol:layer.append(gate([i,j],giv(A[i,0],A[j,0])))
        if layer:apply(A,layer); C.append(layer)
        live=live[::2]
    center=[gate(live,refl(A[live,0]))]+[gate([j],[[-1]]) for j in range(d) if j not in live]
    return C+[center]+adj(C)
X=[[0,1],[1,0]]
def permute(U):
    p=abs(U).argmax(axis=0)
    if np.max(abs(U-np.eye(len(U))[:,p]))>tol:return None
    seen=set(); C=[[],[]]
    for j in range(len(p)):
        if j in seen:continue
        L=[]; k=j
        while k not in seen:
            L.append(k);seen.add(k);k=p[k]
        for t in (0,1):
            for i,a in enumerate(L):
                b=L[(t-i)%len(L)]
                if a<b:C[t].append(gate([a,b],X))
    return [layer for layer in C if layer]
def direct(U):
    P=permute(U)
    return (P,'perm') if P is not None else (sweep(U),'qr')
def lower(U,eps=.01):
    weights=np.sort(abs(U)**2,axis=1)[:,::-1]
    k=1+int(np.max((weights.cumsum(axis=1)<1-4*eps**2-1e-10).sum(axis=1)))
    return (min(k,len(U)-1)-1).bit_length()
def make(edges,mode):
    arcs=sorted(list(edges)+[(b,a) for a,b in edges])
    loc={e:i for i,e in enumerate(arcs)}; n=len(arcs)
    swap=[gate([loc[a,b],loc[b,a]],X) for a,b in edges]
    U=np.eye(n,dtype=complex); C=[]
    for v in sorted(set(a for a,b in arcs)):
        S=[j for j,(a,b) in enumerate(arcs) if a==v]; d=len(S)
        if mode=='haar':
            q,r=np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))
            A=q*(r.diagonal()/abs(r.diagonal()))
            H=sweep(A)
        else:
            x=np.ones(d,dtype=complex) if mode=='flat' else rng.normal(size=d)+1j*rng.normal(size=d)
            x/=np.linalg.norm(x)
            A=refl(x);H=tree(x)
        U[np.ix_(S,S)]=A
        for t,layer in enumerate(H):
            if t==len(C):C.append([])
            C[t]+=[gate([S[i] for i in J],B) for J,B in layer]
    apply(U,swap);C.append(swap)
    return U,C
def graphs():
    yield 'star16',[(0,i) for i in range(1,17)]
    yield 'cycle16',[(i,(i+1)%16) for i in range(16)]
    yield 'path16',[(i,i+1) for i in range(15)]
    yield 'clique8',list(it.combinations(range(8),2))
    yield 'K4x8',list(it.product(range(4),range(4,12)))
    yield 'tree31',[(i,(i-1)//2) for i in range(1,31)]
    yield 'wheel12',[(i,(i+1)%11) for i in range(11)]+[(11,i) for i in range(11)]
    yield 'mixed',[(i,(i+1)%13) for i in range(13)]+[(0,2),(0,3),(0,8),(3,7),(4,7),(9,12)]
def main():
    results=[]
    for graph,edges in graphs():
        for mode in ('flat','weighted','haar'):
            U,C=make(edges,mode)
            A=np.eye(len(U),dtype=complex); B=A.copy()
            for T in range(1,33):
                A=U@A
                for layer in C:apply(B,layer)
                H,method=direct(A)
                E=np.linalg.norm(B-A,2); F=err(H,A)
                L=lower(A);D=len(C)*T;G=len(H)
                assert E<1e-9 and F<1e-9 and L<=min(D,G)
                results.append(dict(graph=graph,m=len(edges),coin=mode,T=T,lower_001=L,repeat=D,
                                    direct=G,method=method,repeat_error=E,direct_error=F))
    with open(out/'circuits.csv','w') as f:
        w=csv.DictWriter(f,fieldnames=results[0].keys());w.writeheader();w.writerows(results)
    for key,rs in it.groupby(results,key=lambda r:(r['graph'],r['coin'])):
        rs=list(rs); wins=[r['T'] for r in rs if r['repeat']>r['direct']]
        print(*key, 'first',min(wins,default='-'),'then',all(i in wins for i in range(min(wins,default=33),33)),
              ' '.join('/'.join(str(r[k]) for k in ('lower_001','repeat','direct')) for r in rs if r['T'] in (1,4,8,16,32)))
    print('cases',len(results),'max error',max(max(r['repeat_error'],r['direct_error']) for r in results))
if __name__=='__main__':main()
