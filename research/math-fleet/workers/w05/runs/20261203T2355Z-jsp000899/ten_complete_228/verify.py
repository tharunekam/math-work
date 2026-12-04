"""Verify real admissions, equality-pattern inequivalence, and simple obstructions for the two new rows."""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import hashlib,json,sys
import sympy as s
D=Path(__file__).resolve().parent
from equivalence import canon,fromkey,refinement

WORDS=('355335555555544332452545545254335415314402203','355354535555354532445555552244425315213203304');IJ=list(combinations(range(10),2))

def pattern(vals):
    color={};a=[[-1]*10 for i in range(10)]
    for (i,j),v in zip(IJ,vals,strict=True):
        if v not in color:color[v]=len(color)
        a[i][j]=a[j][i]=color[v]
    assert len(color)<=6;return tuple(tuple(z) for z in a)

def prescribed(values,M):
    A=pattern(values);assert pattern([M[i][j] for i,j in IJ])==A
    return A

def old(r):
    if 'points' in r:
        S=r['points'];assert len(set(map(tuple,S)))==10
        def ds(p,q):a,b=p[0]-q[0],p[1]-q[1];return a*a+a*b+b*b
        vals=[ds(S[i],S[j]) for i,j in IJ];assert set(vals)==set(r['palette']) and min(vals)>0;return pattern(vals),'lattice'
    if 'regular_order' in r:
        m=r['regular_order'];K=s.QQ.cyclotomic_field(m);z=K.unit
        S=[z**i for i in r['vertices']]+([K.zero] if r['center'] else []);B=[z**((-i)%m) for i in r['vertices']]+([K.zero] if r['center'] else []);assert len(set(S))==10
        vals=[(S[i]-S[j])*(B[i]-B[j]) for i,j in IJ];assert K.zero not in vals;return prescribed(vals,r['matrix']),'circle'
    if r['family']=='two_concentric_pentagons':
        r0=s.sympify(r['radius']);assert r0.is_real and r0.is_positive
        K=s.QQ.algebraic_field(s.sqrt(5),r0);R=K.from_sympy(r0);one=K.one;O=[K.from_sympy(s.expand_trig(s.cos(s.pi*j/5))) for j in range(10)];a=r['shift_pi_over_five']
        def dist(i,j):
            if i//5==j//5:return (2*one-2*O[2*(i-j)%10])*(R*R if i>=5 else one)
            return one+R*R-2*R*O[(2*(j-i)+a)%10]
        vals=[dist(i,j) for i,j in IJ];assert K.zero not in vals;return prescribed(vals,r['matrix']),'pentagons'
    assert r['family']=='harborth_with_axial_pair';h=s.sqrt(3);a=(h-1)/2;S=[(1,0),(-1,0),(0,1),(0,-1)]+[(u*a,v*a) for u,v in product((-1,1),repeat=2)]+[tuple(map(s.sympify,p)) for p in r['extra_points']];assert len(set(S))==10
    vals=[s.expand((S[i][0]-S[j][0])**2+(S[i][1]-S[j][1])**2) for i,j in IJ];assert 0 not in vals;return prescribed(vals,r['matrix']),'Harborth'

def appended(w):
    M=fromkey(tuple(map(int,w)),10);t=2-s.sqrt(3);palette=list(map(s.sympify,(3,t+2,4-t,t,2,1)));assert len(set(palette))==6 and all(p.is_positive for p in palette)
    D=lambda i,j:s.S(0) if i==j else palette[M[i][j]]
    X=[s.expand((1+D(0,i)-D(2,i))/2) for i in range(10)];Y=[s.expand(D(0,1)+D(0,i)-D(1,i)-2*X[1]*X[i]) for i in range(10)]
    assert len(set(zip(X,Y)))==10;assert all(s.expand((X[i]-X[j])**2+(Y[i]-Y[j])**2-D(i,j))==0 for i,j in IJ)
    bisectors=[{'base':[i,j],'apices':L} for i,j in IJ if len(L:=[k for k in range(10) if k not in (i,j) and M[k][i]==M[k][j]])>=3]
    assert bisectors;return M,{'canonical_word':w,'word_sha256':hashlib.sha256(w.encode()).hexdigest(),'squared_colors':list(map(str,palette)),'coordinates':[[str(x),str(y)] for x,y in zip(X,Y)],'bisector_witnesses':bisectors}

def run():
    rows=json.loads((D/'original_226.json').read_text());catalog=[];admit=[];digests=set();words=set()
    for i,(M,f) in enumerate([old(r) for r in rows]+[(appended(w)[0],'new') for w in WORDS]):
        k=canon(M)[0];d=refinement(M);assert d not in digests and k not in words;digests.add(d);words.add(k);word=''.join(map(str,k));catalog.append({'row':i+1,'family':f,'word':word,'refinement':d})
        if f=='new':
            assert word==WORDS[i-len(rows)];admit.append(appended(word)[1])
    assert len(WORDS)+len(rows)==len(words)==len(digests)==228
    (D/'catalog.json').write_text(json.dumps(catalog,indent=2)+'\n');(D/'new_patterns.json').write_text(json.dumps(admit,indent=2)+'\n');print(json.dumps({'admitted_real_euclidean_patterns':len(words),'distinct_canonical_words':len(words),'distinct_refinement_digests':len(digests),'families':dict(Counter(r['family'] for r in catalog)),'new_bisector_witness_counts':[len(b['bisector_witnesses']) for b in admit]}))

if __name__=='__main__':run()
