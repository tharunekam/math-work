"""Independent exact checks of actual residuals, endpoint witnesses and the 432 budget."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copyfile
from subprocess import run
import json

base=Path(__file__).resolve().parent
actuals=closed=0
for s in range(2,8):
    B=1<<s
    for w in range(s):
        W=1<<w
        c=s-w
        for ell in range(w+1):
            D=1<<ell; R=W//D
            for m in range(5):
                upper=(m+1)*B
                hs=[0]
                for e in range(upper):
                    hs.append(hs[-1]+(e//B+(e%B).bit_count()<=m))
                def count(low):
                    lo=max(0,min(upper,low))
                    hi=max(0,min(upper,low+W))
                    return hs[hi]-hs[lo]
                bins=[max(count(j+r) for r in range(D)) for j in range(-W,upper,D)]
                for t in (Q(1,3),Q(10,61),Q(4,5)):
                    G=(1+t)**w
                    s1=t**(-m)*(1+t)**s*(R/(1-t)+1/(1+t))
                    s2=t**(-2*m)*G**2*(R*(1+t*t)**c/(1-t*t)+(1+t*t)**(c-1))
                    assert sum(bins)<=s1 and sum(x*x for x in bins)<=s2
                    actuals+=1
            # Direct weighted integer windows, including the negative boundary,
            # every carry in the base period, and the first repeat across B.
            t=Q(3,5)
            hs=[Q(0)]
            for e in range(B+W):
                hs.append(hs[-1]+t**(e//B+(e%B).bit_count()))
            def val(x):
                return hs[max(0,x+W)]-hs[max(0,x)]
            carry_left=[]; period=[]
            for j in range(-W,B,D):
                endpoints=max(val(j),val(j+D))
                assert all(val(x)<=endpoints for x in range(j,j+D))
                (carry_left if j<0 else period).append(endpoints)
            for p in (1,2):
                tot=sum(x**p for x in carry_left)+sum(x**p for x in period)/(1-t**p)
                expected=(1+t)**(w*p)*(R*(1+t**p)**c/(1-t**p)+(1+t**p)**(c-1))
                assert tot==expected if p==1 else tot<=expected
                closed+=1
H=432
receipt=json.loads((base/'weighted-tail-receipt.json').read_text())
q=Q(1,32)
wm=sum(5*Q(1,2)**(5*j//36-39)*(j/(1-q)+36*q/(1-q)**2)
       for j in range(H,H+36))
assert wm==Q(receipt['pressure_window_sum'])
def linear(q):
    return q**H*(H*(1-q)+q)/(1-q)**2
pressure=Q(5,2)*linear(Q(1,2))+10*linear(Q(1,8))
dense=(32*H+480)*(16896*Q(1,2)**(H//6)+16*2**(H//8)*Q(27,32)**H+2*Q(1,2)**(H//8)+2*Q(1,2)**(2*H))
assert wm+pressure+dense==Q(receipt['all_high_stage_sum'])
assert wm+pressure+dense+Q(49,50)<1
# Check the recorded computation on unmodified inputs in a private directory.
with TemporaryDirectory() as tmp:
    target=Path(tmp)
    for name in ('WEIGHTED_TAIL.md','verify_weighted_tail.py'):
        copyfile(base/name,target/name)
    run(['python3',str(target/'verify_weighted_tail.py')],check=True,capture_output=True)
    assert (target/'weighted-tail-receipt.json').read_bytes()==(base/'weighted-tail-receipt.json').read_bytes()
print('actual finite alphabets',actuals,'direct weighted endpoint powers',closed,'room',float(wm+pressure+dense))
