"""One gate per frozen slab stage with constant-cost dimension steps."""
import gzip
import hashlib
import json
from fractions import Fraction
from pathlib import Path

HERE=Path(__file__).resolve().parent
JOINS=HERE.parents[1]/'joins'
PACKET=HERE/'slab-gate-runs-80-327.json.gz'

def volume_state(n,m):
    coeff=ball=mass=1
    for k in range(1,m+1):
        coeff=coeff*(n-k+1)//k
        ball+=coeff
        mass+=ball
    return coeff,ball,mass

def run():
    runs=json.loads(gzip.decompress(PACKET.read_bytes()))
    receipt=JOINS/'finite-pressure-slab-80-327-step1.json'
    assert hashlib.sha256(receipt.read_bytes()).hexdigest()==runs['receipt_sha256']
    archive=json.loads(receipt.read_bytes())
    prices=[None]
    for name in runs['pressure_names']:
        path=JOINS/name
        assert hashlib.sha256(path.read_bytes()).hexdigest()==archive['pressure_input_sha256'][name]
        d=json.loads(path.read_bytes())
        prices.append((d['tilt'],{r['l']:int(r['pressure_hex'],16) for r in d['rows']}))
    trace=hashlib.sha256()
    total=Fraction(0)
    gates=[0,0];runs_count=0;rows=0
    assert [h for h,_,_ in runs['height_runs']]==list(range(80,328))
    for idx,(h,start,segments) in enumerate(runs['height_runs']):
        assert start==3*h+1
        m=h-1;stop=(64*h+6)//7-1
        dimension=start-36
        states={dimension:volume_state(dimension,m)}
        s=start
        numerator=0
        for count,code in segments:
            runs_count+=1
            assert count>=1
            loss=runs['loss_choices'][code>>6]
            mode=(code>>3)&7
            source=code&7
            assert 0<=mode<=6 and 0<=source<len(prices)
            for _ in range(count):
                while dimension<s:
                    a,v,mass=states[dimension]
                    n=dimension+1
                    assert m<n
                    quotient,remainder=divmod(a*n,n-m)
                    assert not remainder
                    states[n]=quotient,2*v-a,2*mass-v
                    dimension=n
                _,_,M=states[s]
                w=s-loss
                if mode==0:
                    assert source==0
                    l=min(w-2,(15*h+3)//4-6)
                    assert (1<<l)>2*M
                    kind='bridge';cost=9;gates[0]+=1
                else:
                    l=M.bit_length()+mode
                    assert l<=min(w,s-h-2)
                    d=(w-m+1)//m
                    assert d>=2
                    if source==0:
                        bad=((1<<25)*237**l)//(20**l << (12*h))
                    else:
                        tilt,table=prices[source]
                        bad=table[l]>>(tilt*m)
                    D=1<<l;R=1<<(w-l);ball=states[w][1]
                    top=d*d
                    assert 2*M<D
                    assert R*(D-2*M)**2*top**loss*(top-1)>8*bad*ball**2*(top+1)**loss*top
                    kind='separated';cost=8;gates[1]+=1
                units=(6<<w)+(6<<h)+(cost<<l)
                numerator=2*numerator+units
                val=Fraction(units,6<<s)
                key=loss,kind,l
                trace.update(f'{h},{s},{key},{val}\n'.encode())
                states.pop(s-36,None)
                s+=1;rows+=1
        assert s==stop+1
        charge=Fraction(numerator,6<<stop)
        saved=archive['height_rows'][idx]
        assert saved['h']==h and saved['rows']==stop-start+1 and Fraction(saved['charge'])==charge
        total+=charge
    assert Fraction(archive['sum'])==total
    assert trace.hexdigest()==archive['trace_sha256']==runs['trace_sha256']
    assert runs['mode_counts']==dict(zip(['bridge','separated'],gates))
    print('passed',rows,'stages',runs_count,'runs',gates,'trace',trace.hexdigest(),flush=True)
if __name__=='__main__':
    run()
