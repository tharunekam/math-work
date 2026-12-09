"""Exact eight-distance spoke words for one rigid center-plus-four-rim frame."""
import json
from functools import cache
from itertools import combinations,product
from pathlib import Path
from flint import fmpz_mpoly_ctx,fmpz_poly

P=Path(__file__).resolve().parent
R=fmpz_mpoly_ctx.get(('x','y','w'));X,Y,W=R.gens()
Z=R.constant(0);ONE=R.constant(1)
MODELS=json.loads((P.parent/'center-four-rim/low-angular-models.json').read_text())[:10]

class Frame:
    def __init__(self,model):
        self.index=model
        row=MODELS[model];self.h=row['torsion']
        self.phi=sum((int(c)*W**i for i,c in enumerate(fmpz_poly.cyclotomic(self.h))),Z)
        self.pins=[(Z,Z)]+[(self.red(W**(j%self.h)),self.red(W**((-j)%self.h))) for _,j in row['pins']]
        old=[]
        for a,b in combinations(self.pins,2):
            h=self.distance(a,b)
            if h not in old:old.append(h)
        assert len(old)==3
        self.seed=(X,Y)
        self.hues=old+[self.distance(self.seed,a) for a in self.pins]
        self.guards=self.hues+[a-b for a,b in combinations(self.hues,2)]
        assert all(self.guards)
        (u,v),(s,t)=self.pins[1:3]
        self.D=self.red(v*s-u*t);assert self.D
        self.scaled_hues=[self.red(self.D**2*h) for h in self.hues]
        self.scaled=[(self.red(self.D*a),self.red(self.D*b)) for a,b in self.pins+[self.seed]]
        self.form_cache={}
    def red(self,f):
        return f%self.phi
    def distance(self,a,b):
        return self.red((a[0]-b[0])*(a[1]-b[1]))
    def normalized(self,f):
        # Unique constant multiple over Q(w): set the lexicographically leading
        # coefficient in the two physical coordinates equal to one, then clear
        # common rational denominators and integer content.
        if not f:return ()
        coeffs={}
        for (i,j,k),a in f.to_dict().items():
            coeffs.setdefault((int(i),int(j)),{})[int(k)]=int(a)
        leading=coeffs[max(coeffs)]
        from flint import fmpq_poly
        poly=lambda c:fmpq_poly([c.get(i,0) for i in range(max(c)+1)])
        key=tuple(sorted(leading.items()))
        if key not in self.form_cache:
            ph=fmpq_poly(fmpz_poly.cyclotomic(self.h));g,a,b=poly(leading).xgcd(ph)
            assert g==1;self.form_cache[key]=(a%ph,ph)
        a,ph=self.form_cache[key]
        from math import lcm,gcd
        raw=[];d=1
        for (i,j),c in coeffs.items():
            for k,n in enumerate(((a*poly(c))%ph).coeffs()):
                if n:
                    d=lcm(d,int(n.q));raw.append((i,j,k,n))
        out=[(i,j,k,int(n*d)) for i,j,k,n in raw];g=0
        for *_,n in out:g=gcd(g,abs(n))
        return tuple(sorted((i,j,k,n//g) for i,j,k,n in out))
    def word(self,labels):
        a,b,c=(self.hues[i] for i in labels);(u,v),(s,t)=self.pins[1:3]
        f=self.red(a-b+u*v);g=self.red(a-c+s*t)
        point=(self.red(s*f-u*g),self.red(v*g-t*f))
        eq=[[self.red(self.distance(point,self.scaled[0])-self.scaled_hues[labels[0]])]]
        for i in [3,4,5]:
            d=self.distance(point,self.scaled[i])
            eq.append([self.red(d-h) for h in self.scaled_hues])
        return point,eq
    def inventory(self):
        forms=[];keys={};rows=[]
        def ix(f):
            w=self.normalized(f)
            if w not in keys:keys[w]=len(forms);forms.append(w)
            return keys[w]
        zero=ix(Z);cut=[ix(f) for f in self.guards]
        useless=0
        for labels in product(range(8),repeat=3):
            _,groups=self.word(labels)
            equations=[]
            for g in groups:
                ids=sorted({ix(f) for f in g})
                if zero not in ids:equations.append(ids)
            assert equations
            # Exclude a whole record when a required group consists entirely
            # of nonzero constants or one of the globally forbidden equalities.
            if any(all(i in cut or all(a==0 and b==0 for a,b,k,c in forms[i]) for i in g) for g in equations):
                useless+=1;continue
            equations=[[i for i in g if i not in cut and any(a or b for a,b,k,c in forms[i])] for g in equations]
            assert all(equations)
            rows.append({'word':labels,'groups':equations})
        return {'model':self.index,'torsion':self.h,'zero':zero,'guards':cut,'words':rows,'impossibleWords':useless,'forms':forms}

if __name__=='__main__':
    import sys
    m=int(sys.argv[1]);f=Frame(m);d=f.inventory()
    out=Path(sys.argv[2]);tmp=out.with_suffix('.tmp')
    tmp.write_text(json.dumps(d,separators=(',',':'))+'\n');tmp.replace(out)
    print(m,len(d['words']),d['impossibleWords'],len(d['forms']),out.stat().st_size)
