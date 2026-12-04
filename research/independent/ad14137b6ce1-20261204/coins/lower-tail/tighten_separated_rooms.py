"""Tighten h=3..6 from exact signed counts and inherited paper corridors."""
from pathlib import Path
from fractions import Fraction as F
from math import comb,isqrt
import json,sys,time

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
sys.path.insert(0,str(BASE/'joins'))
sys.path.insert(0,str(BASE/'height6-lower'))
from finite_bins import histogram,dual_bound
from wide_bin_moments import moments
from search_height6_lower import room,fingerprint_tail

def table(path):return {int(k):F(v) for k,v in json.loads((BASE/path).read_text())['room'].items()}
old6=table('height6/height6-corridor-receipt.json')
old6.update(table('height6-lower/lower-corridor-receipt.json'))
old3=table('archive/resume-basis/height3-exact-rooms.json')
frozen={3:[],4:[],5:[],6:[]}
for p in ['archive/resume-basis/height3_search_rows.json','archive/resume-basis/height3_dual_rows.json']:
    frozen[3].extend({'s':v[0],'W':v[1],'milli':0} for v in json.loads((BASE/p).read_text()))
for v in json.loads((BASE/'archive/resume-departure/height5_corridor.json').read_text())['stageRows']:
    frozen[5].append({'s':v[0],'W':v[1],'milli':v[5]})
for q,p in [(5,'height5-improvement/height5-improvement-receipt.json'),(6,'height6/height6-corridor-receipt.json'),(6,'height6-lower/lower-corridor-receipt.json')]:
    frozen[q].extend(json.loads((BASE/p).read_text())['rows'])

def old(q,j):
    if q==3:
        r=old3.get(j)
        if j>47:r=F(2*(8192*(j*j+2*j+3)+2),1<<j)
    elif q<6:r=room(q,j)
    elif j in old6:r=old6[j]
    elif j>44:r=fingerprint_tail(j,5)+max(room(5,j),room(4,j-1),room(3,j-2))
    else:r=None
    if 64*q<=7*j:return F(3,64) if r is None else min(r,F(3,64))
    return r

def main():
    allrooms={}
    allrows={}
    started=time.monotonic()
    def lower(q,j):return allrooms.get(q,{}).get(j,old(q,j))
    for h,start in [(3,7),(4,7),(5,13),(6,16)]:
        m=h-1;end=(64*h+6)//7
        badrows=json.loads((BASE/f'joins/exact-bad-budget-{m}.json').read_text())['rows']
        future=min(old(h,end),F(3,64))
        allrooms[h]={end:future};rows=[]
        for s in range(end-1,start-1,-1):
            after_drop=max([lower(q,s-h+q+1) for q in range(3,h)],default=F(0))
            M=sum((m+1-i)*comb(s,i) for i in range(m+1))
            W0=(4**(2*m+1)-1)//3+2*M*M+1
            basecharge=(1<<m)-2
            best=(F(W0+basecharge,1<<s)+max(future,after_drop),{'s':s,'kind':'fingerprint','W':W0})
            inherited=old(h,s)
            if inherited is not None and inherited<best[0]:best=(inherited,{'s':s,'kind':'inherited'})
            for gate in frozen[h]:
                if gate['s']!=s:continue
                value=F(gate['W']+basecharge,1<<s)+max(future,after_drop,F(gate['milli'],1000))
                if value<best[0]:
                    best=(value,{'s':s,'kind':'frozen_gate_new_tail','W':gate['W'],'mask_reserve':str(F(gate['milli'],1000)),'drop_reserve':str(after_drop),'frozen_gate':gate})
            for b in badrows:
                l,bad=b['width'],int(b['bad'])
                if l>=s:break
                rs=[lower(q,s-l+2*q-2) for q in range(3,h)]
                if any(v is None for v in rs):continue
                mask=max((r+F(4*(4**q-1),3*4**q)*F(1<<l,1<<s) for q,r in zip(range(3,h),rs)),default=F(0))
                for w in range(1,s):
                    W=1<<w
                    value=F(W+basecharge,1<<s)+max(future,after_drop,mask)
                    if value>=best[0]:break
                    M1,M2=moments(s,m,l,w)
                    if M1>=W:continue
                    bound=M1+isqrt(4*bad*M2);how='moments'
                    if bound>=W:
                        cs=histogram(s,m,l,w)
                        if sum(k*v for k,v in cs.items())<W:
                            other=dual_bound(cs,bad)
                            if other<bound:bound,how=other,'integer_dual'
                    if bound>=W:continue
                    best=(value,{'s':s,'kind':how,'W':W,'l':l,'w':w,'bad':str(bad),'bound':str(bound),'M1':str(M1),'M2':str(M2),'mask_reserve':str(mask),'drop_reserve':str(after_drop)})
                    break
            value,row=best
            assert value>=future
            future=value;allrooms[h][s]=value;row['room']=str(value);rows.append(row)
            print(json.dumps({'h':h,'s':s,'room':float(value),'kind':row['kind'],'l':row.get('l'),'w':row.get('w')}),flush=True)
        allrows[h]=rows
        out={'scope':'paper lower rooms using separately audited separated-side lemma; no Lean root verdict','root_solved':False,'elapsed_seconds':time.monotonic()-started,
             'room':{str(q):{str(s):str(r) for s,r in sorted(tab.items())} for q,tab in allrooms.items()},'rows':allrows}
        (HERE/'separated-lower-rooms.json').write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':main()
