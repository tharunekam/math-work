"""Compute physical room by charging protected masks at their own stage."""
import json
from pathlib import Path
from fractions import Fraction
from height4_bulk import tail as fingerprint4
from three_digit_catalog import allowance as fingerprint3
here=Path(__file__).resolve().parent
dep=here.parent/'resume-departure'
if not dep.is_dir():dep=here.parent/'coin/resume-departure'
base=here.parent/'resume-basis'
if not base.is_dir():base=here.parent/'coin/resume-basis'
def get():
    rr=json.loads((base/'height3_search_rows.json').read_text())
    hh=json.loads((base/'height3_dual_rows.json').read_text())
    assert [s for s,*_ in rr]==list(range(7,19)) and [s for s,*_ in hh]==list(range(19,47))
    c3={s:Fraction(w+2,1<<s) for s,w,*_ in rr+hh}
    g3=lambda j:sum((v for k,v in c3.items() if k>=j),fingerprint3(47))
    assert g3(7)<Fraction(483,1000)
    gate={j:(32 if j<=16 else 64) for j in range(7,20)}
    dual1=json.loads((dep/'height4_dual_rows.json').read_text())
    bulk=json.loads((here/'height4-bulk.json').read_text())
    dual2=bulk['dualRows']
    charge={j:Fraction(w+6,1<<j) for j,w in gate.items()}
    margin={j:Fraction(7,10) for j in gate}
    for s,w,d,*_ in dual1:
        assert d&(d-1)==0 and 8*d<1<<s
        j=s-(2*d).bit_length()+1
        assert j>=7
        charge[s]=Fraction(w+6,1<<s)
        margin[s]=max(g3(s),g3(j)+Fraction(14*d,1<<s))
    for s,w,*_ in dual2:
        j=s-14
        charge[s]=Fraction(w+6,1<<s)
        margin[s]=max(g3(s),g3(j)+Fraction((1<<15)-1,1<<s))
    assert set(charge)==set(range(7,36))
    exact={36:fingerprint4(36)+g3(36)}
    for j in reversed(range(7,36)):
        exact[j]=charge[j]+max(margin[j],exact[j+1])
    assert all(exact[i]>exact[i+1] for i in range(7,36))
    return exact,margin
if __name__=='__main__':
    rooms,costs=get()
    r={'status':'stage-specific local reserve and cumulative travel on prior checked gates','room':{str(k):str(v) for k,v in rooms.items()},'local':{str(k):str(v) for k,v in costs.items()}}
    (here/'height4-tight-room.json').write_text(json.dumps(r,indent=2)+'\n')
    for k in [7,8,9,10,11,12,13,14,15,16,19,20,21,22,26,28,30,35,36]:print(k,round(float(rooms[k]),7))
