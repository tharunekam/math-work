"""Collapse actual observer points in each exact jointly bound algebraic embedding."""
import itertools,json,subprocess,sys,runpy
from pathlib import Path
from functools import cache
from flint import fmpq_poly
P=Path(__file__).parent;E=runpy.run_path(str(P.parent/'circle-host-exact-phase-pairs.py'));zero=E['zero'];one=E['one']
@cache
def bank(m):
    return json.loads(subprocess.check_output(['node','-e',"console.log(JSON.stringify(require('./residue-scan.js').records("+str(m)+")))"],cwd=P))
def fields(p,q,ub,vb,sgn):
    if q in [(-2,1),(2,1)]:
        yield ('rational second',E['lift'](p).coeffs()),(fmpq_poly(E['lift'](p)),E['x'],one if q==(-2,1) else -one)
        return
    lam,F=E['pieces'](p,q);a=E['phase'](ub,1)+lam*E['phase'](vb,sgn);parts=[f for f in F if not E['disc'](f,a)];assert parts
    for f in parts:yield (lam,f),E['field'](p,q,lam,f)
def exact_points(m,J,u,v,ids):
    B=bank(m);k=[10,6][m];weak=[2,6][m]
    def inv(a):
        g,h,_=a.xgcd(J);assert g==1
        return h%J
    def mul(a,b):return (a*b)%J
    @cache
    def char(i,j):return ((u if i>=0 else inv(u))**abs(i)*(v if j>=0 else inv(v))**abs(j))%J
    Pn=[(char(i,j),char(-i,-j)) for i,j in B['pins']];H=[2-char(i,j)-char(-i,-j) for i,j in B['H']];tok=lambda z:str(z)
    Hset={tok(z) for z in H}
    if len(Hset)<6 or '0' in Hset:return {'inadmissibleHost':True,'unresolved':0,'reachesThreshold':0,'fixedPaletteGrades':[]}
    def dist(a,b):return mul(a[0]-b[0],a[1]-b[1])
    rk=lambda pt:(tok(pt[0]),tok(pt[1]))
    pts={};invalid=0
    for id in ids:
        r=B['words'][id]
        if r[0]==0:
            _,i,j,l,a,b,c=r;T=Pn[j][1]-Pn[i][1];U=Pn[j][0]-Pn[i][0];V=Pn[l][1]-Pn[i][1];W=Pn[l][0]-Pn[i][0];h=mul(T,W)-mul(U,V);e=H[a]-H[b];f=H[a]-H[c];X=mul(e,W)-mul(U,f);Y=mul(T,f)-mul(V,e);checks=[(i,a),(j,b),(l,c)]
        else:
            _,g,i,j,a,b=r;i,j=B['groups'][g][i],B['groups'][g][j];t=char(*B['axes'][g]);h=Pn[j][0]+mul(t,Pn[j][1])-Pn[i][0]-mul(t,Pn[i][1]);Y=H[a]-H[b];X=mul(t,Y);checks=[(i,a),(j,b)]
        assert h,'distinct noncollinear pins and distinct projection levels'
        hi=inv(h);pt=mul(X,hi),mul(Y,hi)
        if pt==(zero,zero) or mul(*pt)==one or any(dist(pt,Pn[i])!=H[j] for i,j in checks):invalid+=1;continue
        if not r[0] and any(pt[0]==mul(char(*a),pt[1]) for a in B['axes']):invalid+=1;continue
        rays={tok(dist(pt,z)) for z in Pn}
        if len(rays|Hset)<=8:pts[rk(pt)]=pt
    points=list(pts.values());rays=[{tok(dist(pt,z)) for z in Pn} for pt in points];edges=[[tok(dist(p,q)) for q in points[:i]] for i,p in enumerate(points)]
    maximum=0;tails=[]
    def walk(sel,start,palette):
        nonlocal maximum
        maximum=max(maximum,len(sel))
        if len(sel)>=k:tails.append((sel,sorted(palette)));return
        for j in range(start,len(points)):
            if len(sel)+len(points)-j<k and len(sel)+len(points)-j<=maximum:break
            b=palette|rays[j]|{edges[j][i] for i in sel}
            if len(b)<=8:walk(sel+[j],j+1,b)
    walk([],0,Hset)
    values={tok(d):d for d in H}
    allpts=Pn+points
    for i,pt in enumerate(allpts):
        for qt in allpts[:i]:
            d=dist(pt,qt);values[tok(d)]=d
    def known_palette(labels):
        allowed=set(labels);f=[values[j] for j in labels];corners=[0,1,2];i,j,k=corners
        T=Pn[j][1]-Pn[i][1];U=Pn[j][0]-Pn[i][0];V=Pn[k][1]-Pn[i][1];W=Pn[k][0]-Pn[i][0];hi=inv(mul(T,W)-mul(U,V));bank={}
        for a,b,c in itertools.product(f,repeat=3):
            e=a-b;g=a-c
            pt=mul(mul(e,W)-mul(U,g),hi),mul(mul(T,g)-mul(V,e),hi)
            if dist(pt,Pn[i])!=a:continue
            if all(tok(dist(pt,z)) in allowed for z in Pn):bank[rk(pt)]=pt
        q=list(bank.values());adj=[[tok(dist(p,r)) in allowed for r in q[:i]] for i,p in enumerate(q)];best=0
        def clique(picked,candidates):
            nonlocal best
            best=max(best,len(picked))
            for n,v in enumerate(candidates):
                if len(picked)+len(candidates)-n<=best:break
                clique(picked+[v],[x for x in candidates[n+1:] if adj[x][v]])
        clique([],list(range(len(q))))
        return {'palette':labels,'candidates':len(q),'maximumIncludingPins':5+best}
    def partial_palette(chosen,labels):
        allowed=set(labels);pool={rk(pt):pt for pt in points};pool[rk((zero,zero))]=(zero,zero)
        hs=[values[t] for t in labels]
        for g,indices in enumerate(B['groups']):
            if len(indices)>=4:continue
            t=char(*B['axes'][g]);lev=[Pn[i][0]+mul(t,Pn[i][1]) for i in indices]
            for a,b in itertools.combinations(range(len(lev)),2):
                ih=inv(lev[b]-lev[a])
                for ha,hb in itertools.permutations(hs,2):
                    Y=mul(ha-hb,ih);pt=(mul(t,Y),Y)
                    if mul(*pt)!=one:pool[rk(pt)]=pt
        forced={rk(points[j]) for j in chosen};base=Pn+[points[j] for j in chosen]
        candidates=[z for key,z in pool.items() if key not in forced]
        spoke=[{tok(dist(z,q)) for q in base} for z in candidates]
        edges=[[tok(dist(z,q)) for q in candidates[:i]] for i,z in enumerate(candidates)];best=0
        def extend(sel,start,labs):
            nonlocal best
            best=max(best,len(sel))
            if best+len(base)>=17:return
            for j in range(start,len(candidates)):
                if len(sel)+len(candidates)-j<=best or best+len(base)>=17:return
                c=labs|spoke[j]|{edges[j][i] for i in sel}
                if len(c)<=8:extend(sel+[j],j+1,c)
        extend([],0,allowed)
        return {'selected':chosen,'palette':labels,'weakOrCalibratedCandidates':len(candidates),'maximumIncludingPins':len(base)+best}
    full=sorted({tuple(h) for x,h in tails if len(h)==8})
    graded=[known_palette(z) for z in full]
    partials=[partial_palette(x,h) for x,h in tails if len(h)==7]
    unresolved=sum(len(h)<7 for x,h in tails)+sum(z['maximumIncludingPins']>=17 for z in graded+partials)
    return {'inputIds':len(ids),'invalid':invalid,'distinctCalibrated':len(points),'maxCalibratedCapped':maximum,'required':k,'reachesThreshold':len(tails),'paletteSizes':sorted({len(t[1]) for t in tails}),'fixedPaletteGrades':graded,**({'sevenPaletteGrades':partials} if partials else {}),'unresolved':unresolved}
def terminal(D,rows):
    out=[];p=tuple(map(int,D['h']))
    for b in rows['tails']:
        i,j,l,sgn=(b[t] for t in ['i','j','l','s']);r=D['seconds'][j];q=tuple(map(int,r['h']));cs=[]
        for (lam,f),V in fields(p,q,D['firstRoots'][i],r['roots'][l],sgn):cs.append({'weight':lam,'component':list(map(str,f)),**exact_points(D['model'],*V,r['ids'])})
        out.append({'binding':[i,j,l,sgn],'pieces':cs})
    return out
if __name__=='__main__':
    w=Path(sys.argv[1]);g=Path(sys.argv[2]);d=terminal(json.loads(w.read_text()),json.loads(g.read_text()));Path(sys.argv[3]).write_text(json.dumps(d,separators=(',',':'))+'\n');print(len(d),sum(c['reachesThreshold']>0 for r in d for c in r['pieces']))
