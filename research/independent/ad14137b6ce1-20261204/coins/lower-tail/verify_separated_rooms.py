"""Replay every selected lower-room transition without searching for gates."""
from pathlib import Path
from fractions import Fraction as F
from math import comb,isqrt
import json,hashlib,time
import tighten_separated_rooms as source

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
data=json.loads((HERE/'separated-lower-rooms.json').read_text())
rooms={int(h):{int(s):F(r) for s,r in tab.items()} for h,tab in data['room'].items()}
def lower(q,j):return rooms.get(q,{}).get(j,source.old(q,j))
checks=[]
for hs,rows in data['rows'].items():
    h=int(hs);m=h-1;end=(64*h+6)//7
    assert rooms[h][end]==min(source.old(h,end),F(3,64))
    bads={r['width']:int(r['bad']) for r in json.loads((BASE/f'joins/exact-bad-budget-{m}.json').read_text())['rows']}
    for row in rows:
        s=row['s'];kind=row['kind'];future=rooms[h][s+1]
        drop=max([lower(q,s-h+q+1) for q in range(3,h)],default=F(0))
        charge=(1<<m)-2
        if kind=='inherited':
            value=source.old(h,s)
        elif kind=='frozen_gate_new_tail':
            gate=row['frozen_gate']
            assert gate in source.frozen[h] and gate['s']==s
            value=F(gate['W']+charge,1<<s)+max(future,drop,F(gate['milli'],1000))
        elif kind=='fingerprint':
            M=sum((m+1-i)*comb(s,i) for i in range(m+1))
            W=(4**(2*m+1)-1)//3+2*M*M+1
            assert row['W']==W
            value=F(W+charge,1<<s)+max(future,drop)
        else:
            l,w=row['l'],row['w'];bad=int(row['bad']);W=1<<w
            assert 1<=l<s and 1<=w<s and bad==bads[l] and row['W']==W
            reserve=max((lower(q,s-l+2*q-2)+F(4*(4**q-1),3*4**q)*F(1<<l,1<<s) for q in range(3,h)),default=F(0))
            assert reserve==F(row['mask_reserve']) and drop==F(row['drop_reserve'])
            M1,M2=source.moments(s,m,l,w)
            assert M1==int(row['M1']) and M2==int(row['M2'])
            if kind=='moments':bound=M1+isqrt(4*bad*M2)
            elif kind=='integer_dual':bound=source.dual_bound(source.histogram(s,m,l,w),bad)
            else:raise ValueError(kind)
            assert bound==int(row['bound'])<W
            value=F(W+charge,1<<s)+max(future,drop,reserve)
        assert value==F(row['room'])==rooms[h][s] and value>=future
        checks.append({'h':h,'s':s,'kind':kind,'passed':True})
    print('Height',h,'all',len(rows),'selected transitions passed.',flush=True)
inputs=[HERE/'tighten_separated_rooms.py',HERE/'verify_separated_rooms.py',HERE/'separated-lower-rooms.json',
        BASE/'joins/finite_bins.py',BASE/'joins/wide_bin_moments.py',BASE/'algebra/SEPARATED_PROTECTION.md',
        BASE/'archive/resume-basis/height3-exact-rooms.json',BASE/'archive/audit/height4-tight-room.json',
        BASE/'archive/resume-departure/height5_corridor.json',BASE/'height5-improvement/height5-improvement-receipt.json',
        BASE/'height6/height6-corridor-receipt.json',BASE/'height6-lower/lower-corridor-receipt.json']
inputs += [BASE/f'joins/exact-bad-budget-{m}.json' for m in range(2,6)]
receipt={'scope':'exact arithmetic for improved h3 through h6 paper rooms', 'root_solved':False,
         'lean_certificate':False,'all_checks_passed':True,'checks':checks,
         'input_sha256':{str(p.relative_to(BASE)):hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs}}
(HERE/'separated-room-replay.json').write_text(json.dumps(receipt,indent=2)+'\n')
