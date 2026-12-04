"""Join verified finite rooms, a finite slab, and the audited infinite tail."""
import argparse,hashlib,json
from fractions import Fraction as F
from pathlib import Path
from verify_sequential_startup import starting_rooms,bridge_guard
HERE=Path(__file__).resolve().parent

def read(path):return json.loads(path.read_bytes())
def main():
    ap=argparse.ArgumentParser();ap.add_argument('first_slab_height',type=int);a=ap.parse_args()
    H=a.first_slab_height
    assert 60<=H<=328
    large=HERE.parent/'weighted-tail/transient-startup-receipt.json'
    fixed=HERE/f'middle-startup-receipt-16-{H-1}.json'
    frozen=read(fixed)
    for p,expected in frozen['input_sha256'].items():
        assert hashlib.sha256((HERE/p).read_bytes()).hexdigest()==expected
    R=starting_rooms()
    h15=HERE/'sequential-startup-through-15.json'
    for h,tab in read(h15)['rows'].items():R[int(h)]={int(j):F(v['room']) for j,v in tab.items()}
    Rpeak={int(h):F(k['room']) for h,k in frozen['heights'].items()}
    assert set(Rpeak)==set(range(16,H))
    slabs=[HERE/'finite-pressure-slab-80-327-step1.json']
    if H<80:slabs.insert(0,HERE/'finite-pressure-slab-60-79-step1.json')
    stage=[r for p in slabs for r in read(p)['height_rows'] if r['h']>=H]
    assert [r['h'] for r in stage]==list(range(H,328))
    for r in stage:
        h=r['h'];assert not r['missing'] and r['rows']==(64*h+6)//7-3*h-1
    minc=min(r['least_loss'] for r in stage)
    slab=sum(F(r['charge']) for r in stage);tail=F(read(large)['all_high_stage_sum'])
    def known(q,j):
        d=R[q]
        if j in d:return min(d[j],F(3,64)) if 64*q<=7*j else d[j]
        assert 64*q<=7*j,(q,j)
        return F(3,64)
    restricted=[];direct=[]
    for q in range(3,H):
        # Every midpoint-to-base dependency enters at least the minimum
        # of the three separately certified dimension lower bounds.
        j=min(2*H+q+2,H+2*q,minc+2+bridge_guard(q))
        assert j>=3*q+1,(q,j)
        if q<=15:
            direct.append((known(q,3*q+1),q));restricted.append((known(q,j),q,j))
        else:
            # Ignoring the extra dimension here only increases the price.
            direct.append((Rpeak[q],q));restricted.append((Rpeak[q],q,j))
    peak=max(direct);exit_peak=max(restricted)
    # Every h>=328 path either enters the explicit base directly or first
    # uses a finite-slab state. Any later sparse-cone terminal costs 3/64.
    base=max(peak[0],max(exit_peak[0],F(3,64))+slab)
    total=base+tail
    assert total<1,(H,float(total),peak,exit_peak)
    files=[*slabs,h15,fixed,large,HERE/'stitch_startup.py']
    result={'scope':'full corridor budget, paper/certificate arithmetic','lean_certificate':False,
            'first_slab_height':H,'least_window_loss':minc,'explicit_base':str(peak[0]),'explicit_base_attained_height':peak[1],
            'restricted_base':str(exit_peak[0]),'restricted_base_attained_height':exit_peak[1],
            'stage_count':sum(r['rows'] for r in stage),'slab':str(slab),'large_tail':str(tail),'total':str(total),'total_decimal':float(total),
            'input_sha256':{str(p.relative_to(HERE.parent)):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
    (HERE/f'corridor-stitch-H{H}.json').write_text(json.dumps(result,indent=2)+'\n')
    print('finite',H-1,'direct',float(peak[0]),'restricted',float(exit_peak[0]),'slab',float(slab),'tail',float(tail),'total',float(total))
if __name__=='__main__':main()
