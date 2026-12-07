"""Bound the additive-energy gap in the 329-point cap-seven relaxation.

Floating-point optimization is exploratory. A positive upper bound merely means
this relaxation did not exclude the size. Rejection requires an exact dual.
"""
import argparse
import gzip
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from exact import IntegerModel, SCALE, read_json, verify

from rank_rows import branch_data, make_row, initial_tags, violated_windows

N = 328
SITES = 2*N + 1

class Rows:
    def __init__(self):
        self.row = []
        self.col = []
        self.entries = []
        self.rhs = []
        self.tags = []

    def add(self, terms, rhs, tag):
        row = len(self.rhs)
        for column, coefficient in terms:
            if coefficient:
                self.row.append(row)
                self.col.append(column)
                self.entries.append(coefficient)
        self.rhs.append(rhs)
        self.tags.append(tag)

    def sparse(self, count):
        return coo_matrix((self.entries, (self.row, self.col)),
                          shape=(len(self.rhs), count)).tocsr()

def run(k, grid, rounds, fixed, forbidden, output, lift=False, warm=False, fourth=False):
    directory=Path(__file__).resolve().parent
    witness=directory/'certificate53.json.gz'
    cert=(read_json(witness)['five'] if witness.exists()
          else read_json(directory.parent/'h4-five/five-gram.json'))
    x = list(range(N+1))
    bounds = [(int(i in fixed), int(i not in forbidden)) for i in x]
    ps = []
    for s in range(SITES):
        pr = []
        for r in range(8):
            if not (r <= min(s+1, SITES-s) and (s>N or r>0) and
                    (s%2==0 or r%2==0) and (s!=0 or r==1) and
                    (s!=1 or r==2) and (s!=2 or r%2==1)):
                continue
            pr.append((len(bounds),r))
            bounds.append((0.0,1.0))
        ps.append(pr)
    ds = [None]+list(range(len(bounds),len(bounds)+N))
    bounds.extend([(0,min(k,N+1-h)) for h in range(1,N+1)])
    es = [None]+list(range(len(bounds),len(bounds)+N))
    bounds.extend([(0,None)]*N)
    edges={}
    if lift:
        for a in range(N+1):
            for b in range(a+1,N+1):
                edges[a,b]=len(bounds)
                bounds.append((0,1))
    atoms=list(range(len(bounds),len(bounds)+len(branch_data())))
    bounds.extend([(0,1)]*len(atoms))
    obj = np.zeros(len(bounds))
    eq = Rows()
    ub = Rows()
    coeff,rhs,_=make_row(['prefix_one'],k,atoms)
    eq.add(coeff,rhs,['prefix_one'])
    for tag in initial_tags():
        coeff,rhs,_=make_row(tag,k,atoms)
        ub.add(coeff,rhs,tag)
    used_windows=set()
    if lift:
        sums=[[] for _ in range(SITES)]
        diffs=[[] for _ in range(N+1)]
        endpoints=[[] for _ in range(N+1)]
        for (a,b),j in edges.items():
            sums[a+b].append((j,-2))
            diffs[b-a].append((j,-1))
            endpoints[a].append((j,1))
            endpoints[b].append((j,1))
            if a in fixed:
                eq.add([(j,1),(b,-1)],0,['forcededge',a,b])
        for s,site in enumerate(ps):
            diag=[(s//2,-1)] if s%2==0 else []
            eq.add(site+diag+sums[s],0,['edge_sum',s])
        for h in range(1,N+1):
            eq.add([(ds[h],1)]+diffs[h],0,['edge_diff',h])
        for i in x:
            eq.add(endpoints[i]+[(i,1-k)],0,['edge_degree',i])
    eq.add([(i,1) for i in x],k,['card'])
    rterms = [(j,r) for site in ps for j,r in site]
    for s,site in enumerate(ps):
        eq.add([(j,1) for j,r in site],1,['one',s])
        if s%2==0:
            eq.add([(j,1) for j,r in site if r%2]+[(x[s//2],-1)],0,['parity',s])
        for j,r in site:
            obj[j]=-r*r
        # Pairs involving preselected points are ordered. When both points
        # are preselected their contribution is accounted for exactly once.
        mandatory = [(a,s-a) for a in fixed if 0<=s-a<=N]
        known = sum(b in fixed for a,b in mandatory)
        unknown = [(x[b],2) for a,b in mandatory if b not in fixed]
        ub.add(unknown+[(j,-r) for j,r in site],-known,['fixedsum',s])
    eq.add(rterms,k*k,['mass'])
    eq.add([(ds[h],1) for h in range(1,N+1)],k*(k-1)/2,['dmass'])
    eq.add([(j,r) for s,site in enumerate(ps) if s%2==1 for j,r in site]
           +[(ds[h],-2) for h in range(1,N+1,2)],0,['odd'])
    eq.add([(j,r*s/N) for s,site in enumerate(ps) for j,r in site]
           +[(i,-2*k*i/N) for i in x],0,['m1'])
    eq.add([(j,r*(s/N)**2) for s,site in enumerate(ps) for j,r in site]
           +[(ds[h],2*(h/N)**2) for h in range(1,N+1)]
           +[(i,-4*k*(i/N)**2) for i in x],0,['m2'])
    for h in range(1,N+1):
        obj[es[h]]=2
        for j in range(min(k,N+1-h)):
            ub.add([(ds[h],2*j+1),(es[h],-1)],j*(j+1),['quad',h,j])
        known = sum(a+h in fixed for a in fixed)
        unknown = ([(x[a+h],1) for a in fixed if a+h<=N and a+h not in fixed]
                   +[(x[a-h],1) for a in fixed if a>=h and a-h not in fixed])
        ub.add(unknown+[(ds[h],-1)],-known,['fixeddiff',h])
    K = cert['K']
    # The verified five-coordinate bound includes a sum of five squares.
    gram_terms = [(j,r*cert['L'][s]/K) for s,site in enumerate(ps) for j,r in site]
    gram_terms += [(ds[h],-2*cert['W'][h]/K) for h in range(1,N+1)]
    gram_rhs = (cert['W'][0]*k-(cert['t']-cert['delta'])*k*k)/K
    ub.add(gram_terms,gram_rhs,['five',[0]*5])
    F = np.array(cert['F']) / np.sqrt(K)
    tables={}
    def spectrum(theta,phase,y):
        key=theta.hex()+'_'+float(phase).hex()
        if key not in tables:
            tables[key]=[
                np.rint(SCALE*np.cos(theta*np.arange(N+1)+phase)).astype(np.int64).tolist(),
                np.rint((SCALE*SCALE)*np.cos(theta*np.arange(SITES)+2*phase)).astype(np.int64).tolist(),
                np.rint((SCALE*SCALE)*np.cos(theta*np.arange(N+1))).astype(np.int64).tolist()]
        return ['spectrum',key,round(SCALE*y)]
    trig=[]
    for m in range(1,grid+1):
        # A grid of low frequencies on 4N+1 lets the signs of cross terms vary.
        a=2*np.pi*m/(4*N+1)
        for phi in (0,np.pi/4,np.pi/2,3*np.pi/4):
            v=np.cos(a*np.arange(N+1)+phi)
            t=[(j,-r*np.cos(a*s+2*phi)) for s,site in enumerate(ps) for j,r in site]
            t += [(ds[h],-2*np.cos(a*h)) for h in range(1,N+1)]
            trig.append((v,t,a,phi))
            ub.add(t,k,spectrum(a,phi,0))
    if warm or fourth:
        if warm:
            prior=read_json(witness)
            tables.update(prior['tables'])
        model=IntegerModel(k,fixed,forbidden,cert,tables,lift=lift)
        added=set()
        def exact_cut(tag):
            key=json.dumps(tag,separators=(',',':'))
            if key in added: return
            added.add(key)
            terms,rhs,scale=model.row(tag)
            ub.add([(j,c/scale) for j,c in terms],rhs/scale,tag)
        if warm:
            for tag,_ in prior['dual']:
                if tag[0] in ('pair','five','spectrum'):
                    exact_cut(tag)
    for iteration in range(rounds+1):
        res=linprog(obj,A_ub=ub.sparse(len(bounds)),b_ub=ub.rhs,
                    A_eq=eq.sparse(len(bounds)),b_eq=eq.rhs,bounds=bounds,
                    method='highs-ipm' if lift else 'highs',options={'time_limit':300})
        if not res.success:
            print(json.dumps({'k':k,'round':iteration,'status':res.status,'message':res.message}),flush=True)
            return
        xx=res.x[:N+1]
        print(json.dumps({'k':k,'fixed':sorted(fixed),'grid':grid,'round':iteration,
                          'energy_gap_upper':round(-res.fun-k*k,6),
                          'active_spacing_rows':len(used_windows),'counts_at_bounds':int(np.sum((xx<1e-7)|(xx>1-1e-7))) }),flush=True)
        if output and -res.fun-k*k < -0.1:
            q=10**26
            model=IntegerModel(k,fixed,forbidden,cert,tables,lift=lift)
            dual=[]
            for rows,vals in ((eq,res.eqlin.marginals),(ub,res.ineqlin.marginals)):
                for tag,val in zip(rows.tags,vals):
                    if not val: continue
                    scale=model.row(tag)[2]
                    m=round(float(val)*q/scale)
                    if m: dual.append([tag,m])
            needed={tag[1] for tag,mul in dual if tag[0]=='spectrum'}
            b={'k':k,'known':sorted(fixed),'excluded':sorted(forbidden),'denominator':q,
               'five':{s:cert[s] for s in ('K','W','L','t','delta','F')},
               'tables':{key:tables[key] for key in sorted(needed)},'dual':dual,'lift':lift}
            try:
                verdict=verify(b)
            except AssertionError as e:
                print('Integer reconstruction pending:',e,flush=True)
            else:
                with gzip.open(output,'wt') as f:
                    json.dump(b,f,separators=(',',':'))
                print(json.dumps(verdict),flush=True)
                return
        if iteration==rounds: return
        for tag in violated_windows(xx):
            key=tuple(tag)
            if key not in used_windows:
                co,rhs,_=make_row(tag,k,atoms);ub.add(co,rhs,tag);used_windows.add(key)
        if fourth:
            for u in (0,41,82,123,164,205,246,287,328):
                center=round(sum((a-u)**2*xx[a] for a in x))
                exact_cut(['m4cut',u,center])
        rr=np.array([sum(res.x[j]*r for j,r in site) for site in ps])
        if lift:
            for (a,b),j in edges.items():
                y=res.x[j]
                if y>xx[a]+1.e-6: ub.add([(j,1),(a,-1)],0,['edge_upper',a,b,a])
                if y>xx[b]+1.e-6: ub.add([(j,1),(b,-1)],0,['edge_upper',a,b,b])
                if y<xx[a]+xx[b]-1-1.e-6:
                    ub.add([(a,1),(b,1),(j,-1)],1,['edge_lower',a,b])
        def add_pair_bounds(pairs, terms, value, axis, target):
            # For membership indicators, max(0,x+y-1) <= xy <= min(x,y).
            # Select a tangent using the current fractional point. Each cut
            # remains valid for every binary indicator vector.
            low=np.zeros(N+1)
            high=np.zeros(N+1)
            constant=0
            lower_mask=0
            upper_mask=0
            for i,(a,b,mult) in enumerate(pairs):
                if a==b:
                    low[a]+=mult
                    high[a]+=mult
                else:
                    if xx[a]+xx[b]>1:
                        lower_mask|=1<<i
                        low[a]+=mult
                        low[b]+=mult
                        constant+=mult
                    if xx[a]<=xx[b]: upper_mask|=1<<i
                    high[a if xx[a]<=xx[b] else b]+=mult
            if low@xx-constant>value+1.e-7:
                ub.add([(i,low[i]) for i in np.nonzero(low)[0]]+
                       [(j,-c) for j,c in terms],constant,
                       ['pair',axis,target,'lower',format(lower_mask,'x')])
            if high@xx<value-1.e-7:
                ub.add([(i,-high[i]) for i in np.nonzero(high)[0]]+terms,0,
                       ['pair',axis,target,'upper',format(upper_mask,'x')])
        for s,site in enumerate(ps):
            add_pair_bounds(((a,s-a,1 if 2*a==s else 2) for a in
                             range(max(0,s-N),s//2+1)),site,rr[s],'sum',s)
        for h in range(1,N+1):
            add_pair_bounds(((a,a+h,1) for a in range(N+1-h)),
                            [(ds[h],1)],res.x[ds[h]],'diff',h)
        # Locate the most violated projected covariance among all Fourier
        # frequencies of a 4096-point grid, allowing an arbitrary phase.
        freq=4096
        hats=np.fft.rfft(rr,n=freq)
        hatx=np.fft.rfft(xx,n=freq)
        hd=np.fft.rfft([0]+[res.x[ds[h]] for h in range(1,N+1)],n=freq)
        cx,sx=hatx.real,-hatx.imag
        gram=np.empty((len(hats),2,2))
        gram[:,0,0]=(k+2*hd.real+hats.real)/2-cx*cx
        gram[:,1,1]=(k+2*hd.real-hats.real)/2-sx*sx
        gram[:,0,1]=gram[:,1,0]=-hats.imag/2-cx*sx
        values,vectors=np.linalg.eigh(gram)
        selected=[]
        for idx in np.argsort(values[:,0]):
            if len(selected)==12 or values[idx,0]>=-1.e-7: break
            if any(abs(idx-i)<=4 for i in selected): continue
            selected.append(idx)
            theta=2*np.pi*idx/freq
            ca,sa=vectors[idx,:,0]
            shift=np.arctan2(sa,ca)
            vv=np.cos(theta*np.arange(N+1)-shift)
            y=xx@vv
            projection=np.cos(theta*np.arange(SITES)-2*shift)
            line=[(j,-r*projection[s]) for s,site in enumerate(ps) for j,r in site]
            line += [(ds[h],-2*np.cos(theta*h)) for h in range(1,N+1)]
            ub.add(line+list(zip(x,4*y*vv)),k+2*y*y,spectrum(theta,-shift,y))
        center=xx @ F
        ub.add(gram_terms+list(zip(x,2*(F @ center))),gram_rhs+center @ center,
               ['five',np.rint(center*np.sqrt(K)).astype(np.int64).tolist()])
        for v,t,theta,phase in trig:
            y=xx@v
            # 2(sum cos)^2 = k + 2 sum cos(h)d_h + sum cos(s+phase)r_s.
            # 2z² >= 4yz-2y² gives an affine lower bound on the left side.
            if abs(y)>1e-8:
                ub.add(t+list(zip(x,4*y*v)),k+2*y*y,spectrum(theta,phase,y))

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('k',type=int)
    parser.add_argument('--grid',type=int,default=12)
    parser.add_argument('--rounds',type=int,default=2)
    parser.add_argument('--fixed',type=int,nargs='*',default=[0,1])
    parser.add_argument('--forbidden',type=int,nargs='*',default=[])
    parser.add_argument('--output',type=Path)
    parser.add_argument('--lift',action='store_true')
    parser.add_argument('--warm',action='store_true')
    parser.add_argument('--fourth',action='store_true')
    args=parser.parse_args()
    run(args.k,args.grid,args.rounds,set(args.fixed),set(args.forbidden),args.output,args.lift,args.warm,args.fourth)
