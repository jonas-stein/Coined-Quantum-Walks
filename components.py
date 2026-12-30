"""Fresh process after mesh.py, with OPENBLAS_NUM_THREADS=1, same seed."""
import csv, statistics
from collections import Counter
import numpy as np
from bench import gate, err, tree, graphs, make, lower, permute, tol, out, refl
from mesh import optical

def anchored(M,eps=.01):
    """Output j must include input j in its causal cone."""
    w=abs(M)**2
    first=w.diagonal().copy()[:,None]
    np.fill_diagonal(w,0)
    cumulative=first+np.column_stack((np.zeros(len(w)),np.sort(w,axis=1)[:,::-1][:,:-1].cumsum(axis=1)))
    k=1+int(np.max((cumulative < 1-4*eps**2-1e-10).sum(axis=1)))
    return (min(k,len(w)-1)-1).bit_length()

def components(M):
    pattern=abs(M)>tol
    seen=set()
    for i in range(len(M)):
        if i in seen:continue
        X=[i]
        while True:
            Y=list(np.flatnonzero(pattern[:,X].any(axis=1)))
            Z=list(np.flatnonzero(pattern[Y,:].any(axis=0)))
            if X==Z:break
            X=Z
        assert len(X)==len(Y) and not seen.intersection(X)
        seen.update(X)
        yield X,Y
    assert len(seen)==len(M)

def split(M):
    p=np.zeros_like(M)
    blocks=list(components(M))
    levels=[[],[]]
    refl_count=0
    for X,Y in blocks:
        p[Y,X]=1
        H=M[np.ix_(Y,X)]
        C=optical(H)
        F=C
        if len(X)>1:
            Q=H+np.eye(len(X))
            z=Q[:,np.argmax(np.linalg.norm(Q,axis=0))]
            if np.linalg.norm(z)>tol:
                a=z/np.linalg.norm(z)
                if np.max(abs(refl(a)-H))<tol:
                    R=tree(a)
                    if len(R)<len(C):
                        F=R
                        refl_count+=1
        for layers,Hs in zip(levels,(C,F)):
            for t,st in enumerate(Hs):
                if len(layers)==t:layers.append([])
                layers[t].extend(gate([int(X[k]) for k in ids],G) for ids,G in st)
    routing=permute(p)
    assert routing is not None
    return (levels[0]+routing,levels[1]+routing,len(blocks),max(len(X) for X,_ in blocks),refl_count,len(routing))

def main():
    with (out/'mesh.csv').open() as f: refs=list(csv.DictReader(f))
    results=[]
    for name,edges in graphs():
        for mode in ('flat','weighted','haar'):
            U,C=make(edges,mode)
            A=np.eye(len(U),dtype=complex)
            step_lb=max(anchored(U),anchored(U.conj().T))
            for t in range(1,33):
                A=U@A
                r=refs[len(results)]
                assert (name,mode,t,lower(A))==(r['graph'],r['coin'],int(r['T']),int(r['lower_001']))
                H,F,num,bmax,reflections,routing=split(A)
                E=err(H,A); G=err(F,A)
                assert E<1e-9 and G<1e-9
                fwd=anchored(A); bwd=anchored(A.conj().T)
                fixed=max(fwd,bwd)
                old=min(int(r[k]) for k in ('direct','repeat','mesh_direct','mesh_repeat'))
                best=min(old,len(F))
                assert lower(A)<=fixed<=best
                results.append(dict(graph=name,coin=mode,T=t,base_lb=lower(A),row_lb=fwd,col_lb=bwd,fixed_lb=fixed,
                     repeat_lb=step_lb*t,components=num,max_block=bmax,tree_blocks=reflections,route=routing,
                     base=old,split_mesh=len(H),split_tree=len(F),best=best,split_mesh_error=E,split_tree_error=G))
    assert len(results)==len(refs)==768
    with (out/'components.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=results[0].keys());w.writeheader();w.writerows(results)
    r=results
    print('Maximum spectral errors',max(x['split_mesh_error'] for x in r),max(x['split_tree_error'] for x in r))
    print('Improved row lower',sum(x['fixed_lb']>x['base_lb'] for x in r))
    print('Trees and mesh',sum(x['tree_blocks']>0 for x in r),sum(x['split_mesh']<x['base'] for x in r),
          sum(x['split_tree']<min(x['base'],x['split_mesh']) for x in r),sum(x['best']<x['base'] for x in r))
    print('Targets with >1 component',sum(x['components']>1 for x in r))
    print('Strict improvements',Counter(x['graph'] for x in r if x['best']<x['base']))
    for t in (1,8,32,None):
        a=[x for x in r if t is None or x['T']==t]
        print('T',t,'sample size',len(a),'base below repeated lower',sum(x['base']<x['repeat_lb'] for x in a),
              'enhanced below repeated lower',sum(x['best']<x['repeat_lb'] for x in a),
              'best=fixed lower',sum(x['best']==x['fixed_lb'] for x in a))
        for cost,lb in [('base','base_lb'),('base','fixed_lb'),('best','fixed_lb')]:
            ratios=[x[cost]/x[lb] for x in a if x[lb]>0]
            print(cost,lb,len(ratios),statistics.median(ratios),max(ratios))
    print('Cycle',[(x['T'],x['fixed_lb'],x['split_tree'],x['best']) for x in r if x['graph']=='cycle16' and x['coin']=='weighted'])
    print('Star',r[1])
if __name__=='__main__':main()
