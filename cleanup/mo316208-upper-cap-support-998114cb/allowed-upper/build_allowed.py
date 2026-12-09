"""Rank all 720 upper maps using only the immutable generation-10 lower forests."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
BASE=Path(__file__).resolve().parent
PINS={
 'normal-port-menu.json':'0cdd427febc3cd3e94e6aa0b039ccf426e1fe0030ecefae4783be966d3d816b7',
 'normal-target-spins.json':'94553f6ea5c763a0d165ac46c5f2aa96b9c0017e4b29a3994acea8d3f4ec3c95',
 'reverse-port-menu.json':'8c301c91839803b56ee8ee27c03b7d969c466fc802867f216b68c7ff562a7fd9',
 'Q-menus.json':'a53e27b855266bd9a1a0a4866b75c5f900c65a5874bc7c5e5d3a6d0b6b99aa98'}
def read(name):
    raw=(BASE/'inputs'/name).read_bytes()
    if sha256(raw).hexdigest()!=PINS[name]:raise ValueError(f'input digest for {name}')
    return json.loads(raw)
def spin(u,m):
    # Lower exit i chooses the corresponding upper entry after the strand spin.
    return [k if k<3 else 3+(k-3+m)%3 for k in
            [u[j] for j in (0,1,2+(-m)%2,2+(1-m)%2,4+(-m)%2,4+(1-m)%2)]]
def joined(l,v):
    p=0;seen=set()
    while p not in seen:seen.add(p);p=v[l[p]]
    return p==0 and len(seen)==6
def lower(t,rec,packet,si,so):
    edges=[tuple(e) for e in rec['edges']]
    assert sum(Fraction(1,a*a-b*b) for a,b in edges)==0
    full=edges+[(t+8*j+a,t+8*j+b) for j in range(71) for a,b in packet]
    nxt=dict(full);assert len(full)==len(nxt)==len({b for _,b in full})
    starts=[rec['source'],*si,t+241,t+249,t+257];ends=[*so,t+240,t+248,t+242,t+250]
    used=set();w=[]
    for p in starts:
        while p not in ends:
            assert p in nxt and p not in used;used.add(p);p=nxt[p]
        w.append(ends.index(p))
    assert len(set(w))==6 and w==rec['wiring'] and all(a in used for a,b in edges)
    return w
def load_forests(names):
    q=read('Q-menus.json')['packet']; phase={t:[] for t in range(22,30)}
    for name in names:
        data=read(name); si=data['missing_in'];so=data['missing_out']
        for rr in data['results']:
            t=rr['t']
            for i,rec in enumerate(rr['records']):
                w=lower(t,rec,q,si,so)
                if not any(rec==r['lower'] for r in phase[t]):
                    phase[t].append({'origin':name,'t':t,'index':i,'lower':rec,'wiring':w})
    return phase
def screen(phase):
    winners=[];hist=Counter();all_counts=[]
    for u in permutations(range(6)):
        choices=[]
        for t,rs in phase.items():
            for m in range(2,8):
                v=spin(u,m)
                for j,r in enumerate(rs):
                    if joined(r['wiring'],v):
                        choices.append(j);break
        hist[len(choices)]+=1;all_counts.append([list(u),len(choices)])
        if len(choices)==48:winners.append({'U':list(u),'choice_ids':choices})
    return winners,dict(sorted(hist.items())),all_counts
def dump(name,x):
    (BASE/name).write_text(json.dumps(x,separators=(',',':'))+'\n')
def main():
    phase=load_forests(['normal-port-menu.json','normal-target-spins.json'])
    winners,hist,all_counts=screen(phase)
    assert len(winners)==30 and sum(map(len,phase.values()))==70
    dump('allowed_maps.json',[w['U'] for w in winners])
    # choices indexed in the eight ordered t-blocks of six ascending m values.
    dump('witness_choices.json',{'phase_range':[22,29],'spin_range':[2,7],'forest_records':phase,'maps':winners,'source_pins':PINS})
    reverse=load_forests(['reverse-port-menu.json'])
    rw,rh,_=screen(reverse);assert not rw
    dump('coverage.json',{'forward_union_histogram':hist,'forward_720':all_counts,'reverse_histogram':rh,'reverse_universal':len(rw),'forward_forest_counts':[len(v) for v in phase.values()],'reverse_forest_counts':[len(v) for v in reverse.values()]})
if __name__=='__main__':main()
