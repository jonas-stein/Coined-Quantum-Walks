"""Independent rectangular-mesh comparison using the same inputs as bench.py.
Invoke as a fresh process so that the RNG is initialized at the original seed."""
from bench import np, out, csv, tol, giv, gate, err, graphs, make, permute, lower
def optical(U):
    A=U.copy()
    d=len(U)
    left=[];right=[]
    for i in range(d-1):
        for j in range(i+1):
            if i%2==0:
                row=d-1-j; col=i-j
                ix=[col,col+1]
                a,b=A[row,ix]
                if abs(a)<tol: continue
                G=np.array([[-b,a.conjugate()],[a,b.conjugate()]])/np.hypot(abs(a),abs(b))
                A[:,ix]=A[:,ix]@G
                right.append((ix,G.conj().T))
            else:
                row=d+j-i-1; col=j
                ix=[row-1,row]
                if abs(A[row,col])<tol:continue
                G=giv(*A[ix,col])
                A[ix,:]=G@A[ix,:]
                left.append((ix,G.conj().T))
    diag=A.diagonal()/abs(A.diagonal())
    seq=right+[(ix,diag[ix].conj()[:,None]*G*diag[ix][None,:]) for ix,G in left[::-1]]
    last=[0]*d; C=[]
    for (a,b),G in seq:
        t=max(last[a],last[b])
        if t==len(C):C.append([])
        C[t].append(gate([a,b],G))
        last[a]=last[b]=t+1
    assert len(C)<=d
    phases=[gate([j],[[z]]) for j,z in enumerate(diag) if abs(z-1)>tol]
    return C+([phases] if phases else [])
def main():
    rows=list(csv.DictReader(open(out/'circuits.csv')))
    n=0
    for name,edges in graphs():
        for mode in ('flat','weighted','haar'):
            U,C=make(edges,mode)
            S=sorted(edges+[(v,u) for u,v in edges])
            V=U[[S.index((b,a)) for a,b in S],:]
            # Reconstruct the local mesh including its phases for general coins.
            if mode=='haar':
                local=[]
                for v in sorted(set(a for a,b in S)):
                    ix=[i for i,(a,b) in enumerate(S) if a==v]
                    for t,layer in enumerate(optical(V[np.ix_(ix,ix)])):
                        if len(local)==t:local.append([])
                        local[t]+=[gate([ix[i] for i in ids],G) for ids,G in layer]
                local.append(C[-1])
            else:local=C
            E=err(local,U)
            assert E<1e-9
            A=np.eye(len(U),dtype=complex)
            for t in range(1,33):
                A=U@A
                R=rows[n]; n+=1
                assert (name,mode,t,lower(A))==(R['graph'],R['coin'],int(R['T']),int(R['lower_001']))
                D=permute(A)
                if D is None:D=optical(A)
                e=err(D,A)
                assert e<1e-9 and int(R['lower_001'])<=min(len(local)*t,len(D))
                R.update(mesh_repeat=len(local)*t,mesh_direct=len(D),mesh_local_error=E,mesh_direct_error=e)
            print(name,mode,len(local),min([int(r['T']) for r in rows[n-32:n] if r['mesh_direct']<r['mesh_repeat']],default=0),flush=True)
    with open(out/'mesh.csv','w') as f:
        w=csv.DictWriter(f,fieldnames=rows[0].keys());w.writeheader();w.writerows(rows)
if __name__=='__main__':main()
