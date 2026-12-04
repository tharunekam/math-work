"""Build 48 finite Lean orbit records once a compatible high cap and lower menus exist."""
from collections import defaultdict
from fractions import Fraction
import argparse
import json
from pathlib import Path

from lift48 import FIRST, INSERT
from verify import HERE, PACKET, SMALL_IN, SMALL_OUT


def unpack_low(data):
    if 'phases' in data:
        return data['phases'],data['missing_in'],data['missing_out']
    return data,list(SMALL_IN),list(SMALL_OUT)


def shifted(z):
    return z>=FIRST[z%48]


def check_poles(n,t,caps):
    constant=Fraction()
    poles=defaultdict(Fraction)
    for x,y in caps:
        sx,sy=shifted(x),shifted(y)
        a,b=t+x,t+y
        if sx and sy:
            u,v=n-a,n-b
            poles[Fraction(u+v,2)]+=Fraction(1,2*(v-u))
        elif sx or sy:
            high,low=(a,b) if sx else (b,a)
            assert 0<low<high
            u=n-high
            val=Fraction(1 if sx else -1,2*low)
            poles[u+low]+=val
            poles[u-low]-=val
        else:
            constant+=Fraction(1,a*a-b*b)
    assert constant==0 and not any(poles.values())


def choose_orbit(high,low_menu,t,m,check_cost=True):
    C=high['C']
    n=t+C+8*m
    absolute=lambda u:n-u if u>=0 else -u
    top=[(absolute(u)-t,absolute(v)-t) for u,v in high['edges']]
    starts=absolute(high['source'])-t
    terminal=absolute(high['sink'])-t
    bulk=[(a+8*j,b+8*j) for j in range(m+1) for a,b in PACKET]
    dom=set(range(1-t,n+1-t))
    for row in low_menu:
        caps=[(a-t,b-t) for a,b in row['edges']]+top
        if any(e in INSERT for e in caps):continue
        pairs=caps+bulk
        succ=dict(pairs)
        if len(succ)!=n-1 or len(set(succ.values()))!=n-1:continue
        if set(succ)!=dom-{terminal} or set(succ.values())!=dom-{starts}:continue
        word=[starts];seen={starts}
        while word[-1] in succ:
            v=succ[word[-1]]
            if v in seen:break
            seen.add(v);word.append(v)
        if len(word)!=n or word[-1]!=terminal:continue
        if check_cost:
            check_poles(n,t,caps)
            assert sum((Fraction(1,(t+x)**2-(t+y)**2) for x,y in pairs),Fraction())==0
        return dict(t=t,extra=m-2,caps=caps,first=word[0],rest=word[1:])
    return None


def lean_rows(start,records):
    def pairs(edges):
        return '['+','.join(f'({x},{y})' for x,y in edges)+']'
    def ints(xs):
        return '['+','.join(map(str,xs))+']'
    names=[]
    out=['import Raw48','import Mathlib.Tactic.IntervalCases','namespace MO316208Lift.Generated','open MO316208Lift',
         'set_option maxRecDepth 131072','set_option maxHeartbeats 20000000','']
    for i,d in enumerate(records):
        name=f'record{i}';names.append(name)
        out.append(f"def {name} : RawOrbit := ⟨{d['t']},{d['extra']},{pairs(d['caps'])},{d['first']},{ints(d['rest'])}⟩")
        out.append(f'theorem check{i} : {name}.check {start+i}=true := by decide +kernel')
    out+=['','def records (r : Fin 48) : RawOrbit :=', '  match r.val with']
    for i,name in enumerate(names[:-1]):out.append(f'  | {i} => {name}')
    out+=['  | _ => record47','',f'theorem verified (r : Fin 48) : (records r).check ({start}+r.val)=true := by',
          '  obtain ⟨i,hi⟩ := r','  interval_cases i <;> first']
    out.extend(f'  | exact check{i}' for i in range(48))
    out+=['','#print axioms verified','end MO316208Lift.Generated','']
    return '\n'.join(out)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--high',type=Path,required=True)
    p.add_argument('--low',type=Path,required=True)
    p.add_argument('--min-m',type=int,default=2)
    p.add_argument('--lean',type=Path,required=True)
    args=p.parse_args()
    assert args.min_m>=2
    high=json.loads(args.high.read_text())
    menus,inc,out=unpack_low(json.loads(args.low.read_text()))
    assert sorted(-v for _,v in high['edges'] if v<0)==sorted(inc)
    assert sorted(-u for u,_ in high['edges'] if u<0)==sorted(out)
    t0=min(map(int,menus))
    assert set(menus)==set(map(str,range(t0,t0+8)))
    start=t0+high['C']+8*args.min_m;records=[];missing=[]
    for r in range(48):
        t=t0+r%8;m=args.min_m+r//8
        data=choose_orbit(high,menus[str(t)],t,m)
        if data is None:missing.append((t,m,start+r))
        records.append(data)
    if missing:
        raise SystemExit(f'Missing single-path lower forests at (t,m,n)={missing}')
    args.lean.write_text(lean_rows(start,records))
    print(f'Checked and emitted all 48 orbit bases starting at {start}.')

if __name__=='__main__':main()
