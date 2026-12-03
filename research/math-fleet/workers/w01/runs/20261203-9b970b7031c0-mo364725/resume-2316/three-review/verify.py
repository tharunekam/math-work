"""Independent verification fixing the port, rather than classifying triangle triples."""
import hashlib, itertools, json, pathlib

root = pathlib.Path(__file__).parent
source = root.parent / 'dense-geometry' / 'THREE-EXCEPTIONS.md'
port_vertices = (0,1,2,3)
port = {(0,1):1,(1,2):1,(2,3):1,(0,3):-1}

def tri(t):
    a,b,c=t
    return {(a,b):1,(b,c):1,(a,c):-1}

def det(a):
    a=[list(r) for r in a]; sign=1; previous=1
    n=len(a)
    for k in range(n-1):
        pivot=next((i for i in range(k,n) if a[i][k]),None)
        if pivot is None:return 0
        if pivot!=k:a[k],a[pivot]=a[pivot],a[k];sign=-sign
        p=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                numerator=p*a[i][j]-a[i][k]*a[k][j]
                assert numerator % previous==0
                a[i][j]=numerator//previous
        for i in range(k+1,n):a[i][k]=0
        previous=p
    return sign*a[-1][-1]

hist={}; bad=[]; tested=0
triangles=list(itertools.combinations(range(7),3))
for ts in itertools.combinations(triangles,3):
    cols=[tri(t) for t in ts]+[port]
    edges=sorted(set().union(*(set(c) for c in cols)))
    rows=[(e,[c.get(e,0) for c in cols]) for e in edges]
    rows=[(e,r) for e,r in rows if sum(x!=0 for x in r)>=2]
    for selected in itertools.combinations(rows,4):
        mat=[r for _,r in selected]
        if any(sum(r[j]!=0 for r in mat)<2 for j in range(4)):continue
        tested+=1
        d=abs(det(mat));hist[d]=hist.get(d,0)+1
        assert d<=2
        if d>1:
            common=set(ts[0]).intersection(*map(set,ts[1:]))
            union=set().union(*map(set,ts))
            assert len(common)==1 and union-common==set(port_vertices)
            bad.append({'triangles':ts,'rows':[e for e,_ in selected],'determinant_abs':d})

result={'method':'Fix oriented quadrilateral 0123; enumerate all 6545 triples on 7 vertices; Bareiss exact determinants, no imported author code.',
        'completeness':'In an irreducible 4-row minor each triangle has at least two used edges, hence all its vertices occur on used edges. Every vertex outside the port occurs in at least two triangles. At least three distinct port vertices occur in the triangle family because the port has at least two used edges. The nine triangle-vertex incidences therefore allow at most three outside vertices. These may be relabelled 4,5,6.',
        'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
        'triangle_triples':len(list(itertools.combinations(triangles,3))),
        'irreducible_minors':tested,'absolute_determinant_histogram':hist,
        'bad_minor_count':len(bad),'all_bad_ports_have_unique_tetrahedron':True,
        'bad_minors':bad,'scope':'Independent local incidence certificate only; ordinary proof review recorded separately. No Lean claim.'}
(root/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='bad_minors'},indent=2))
