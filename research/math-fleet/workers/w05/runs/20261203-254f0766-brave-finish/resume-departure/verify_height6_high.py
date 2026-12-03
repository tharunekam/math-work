"""Verify symbolic height-six bin gates and their local room recurrence."""
import json
from fractions import Fraction
from verify_height5 import HERE,ROOM3,ROOM4
from symbolic_bin_gate import certify

G5={int(k):Fraction(v) for k,v in json.loads((HERE/'height5_corridor.json').read_bytes())['room'].items()}

def capacities(s,v,milli):
    remaining=Fraction(milli,1000)-Fraction(1<<(v+1),1<<s)
    result=[]
    for i in range(v-1,-1,-1):
        l=s-i
        cap=2
        if l>=7 and Fraction(ROOM3.get(l,116),1000)<=remaining:
            cap=3
        if cap==3 and ROOM4[min(l,36)]<=remaining:
            cap=4
        if cap==4 and l>=15 and G5[min(l,38)]<=remaining:
            cap=5
        result.append(cap)
    return tuple(result)

if __name__=='__main__':
    raw=json.loads((HERE/'height6_high_stages.json').read_bytes())
    assert [r[0] for r in raw]==list(range(27,55))
    next_room=Fraction(3,64)
    rows=[]
    for s,v,w,milli in reversed(raw):
        caps=capacities(s,v,milli)
        missing,first,second,upper=certify(s,6,v,w,caps)
        assert upper<1<<w,(s,upper)
        terminal=max(G5[min(s,38)],ROOM4[min(s-1,36)],Fraction(ROOM3.get(s-2,116),1000))
        room=Fraction((1<<w)+30,1<<s)+max(Fraction(milli,1000),terminal,next_room)
        assert room>=next_room
        rows.append(dict(s=s,v=v,w=w,reserveMilli=milli,missing=missing,firstMoment=first,
                         secondMoment=second,upper=upper,room=str(room)))
        next_room=room
    assert next_room<Fraction(757,1000)
    receipt={'status':'exact symbolic weighted-bin and signed-frontier replay under previous paper results',
             'room27':str(next_room),'rows':list(reversed(rows)),'rootSolved':False}
    (HERE/'height6_high_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(len(rows),'symbolic bin gates; Gamma6(27) =',next_room)
