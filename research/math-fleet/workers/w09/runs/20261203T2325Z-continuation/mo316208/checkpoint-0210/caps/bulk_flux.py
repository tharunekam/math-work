"""Necessary mod-four test for a finite translating one-sink upper cap, for even periods."""
import argparse,io,json
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from known_orbit import create

def screen(period,packet):
    q=period;assert q%2==0
    assert len(packet)==q and {a%q for a,b in packet}=={b%q for a,b in packet}==set(range(q))
    groups=defaultdict(list)
    for a,b in packet:groups[-a-b].append((-a,-b))
    weights=[]
    for es in groups.values():
        assert sum(Fraction(1,a-b)for a,b in es)==0
        begin=min(x for e in es for x in e);shift=begin%q-begin
        row=[(a+shift,b+shift) for a,b in es]
        # Negative period translates contribute all occupied slots at the raw seam x=0.
        f=sum((int(a%2==0)*(a//q)-int(b%2==0)*(b//q)) for a,b in row)
        weights.append(f)
    masks=create(q,packet,io.StringIO());flux=[];totals=[]
    for m in masks:
        f=total=0
        for i in range((m.bit_length()+1)//2):
            d=((m>>(2*i))&1)-((m>>(2*i+1))&1);total+=d;f+=(i%2==0)*d
        flux.append(f);totals.append(total)
    assert set(totals)=={1};assert len({k%4 in (0,1) for k in flux})==1
    allowed=sum(weights)%4 in (0,1);assert allowed==(flux[0]%4 in (0,1))
    return {'period':q,'motif_weights_at_raw_seam':weights,'raw_even_flux':sum(weights),'normalized_even_fluxes':flux,'passes_mod4_necessary_condition':allowed,'has_normalized_zero_odd_transfer_option':any(k in (0,1)for k in flux)}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('files',nargs='+');p.add_argument('--out');a=p.parse_args();rows=[]
    for f in a.files:
        d=json.loads(Path(f).read_text());j=screen(d['period'],d['edges']);j['file']=Path(f).name;rows.append(j)
    s=json.dumps(rows,indent=2);print(s)
    if a.out:Path(a.out).write_text(s+'\n')
