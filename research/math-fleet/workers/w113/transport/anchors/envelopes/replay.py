"""Bind the compact certificate to the native N3 data and a separate exact upper-bound checker."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('numbers',type=Path);p.add_argument('certificate',type=Path);p.add_argument('output',type=Path)
    args=p.parse_args();base=Path(__file__).resolve().parent
    assert sha(args.numbers)=='4f81c39f2c30103de6e2768cb8c9bf1824f0d255f487148c93b5ff18cbb0a4f7'
    parsed=re.findall(r'⟨(\d+), #\[([\d, ]+)\], #\[([\d, ]+)\]⟩',args.numbers.read_text())
    cert=[tuple(map(int,line.split())) for line in args.certificate.read_text().splitlines()[1:]]
    assert len(parsed)==len(cert)==1776
    inputs=[];radii=[];energy=[];linear=[]
    edge_text=re.search(r'^def orderedCost.*? := 2 \* \((.+)\)$',args.numbers.read_text(),re.M)[1]
    edges=[tuple(map(int, m)) for m in re.findall(r'coord x (\d+) \* coord x (\d+)',edge_text)]
    assert len(edges)==len(set(edges))==28
    for (d,s,previous),(mask,pivot,a,b) in zip(parsed,cert):
        d=int(d);w=list(map(int,s.split(',')));u=[w[i]*b if mask>>i&1 else 0 for i in range(13)]
        if pivot<13:u[pivot]=a
        assert d==sum(w) and all(0<=t<=k*b for t,k in zip(u,w))
        q=Fraction(2*sum(u[i]*u[j] for i,j in edges),(d*b)**2);E=Fraction(sum(u),d*b)
        assert q<=Fraction(1,25) and E>=Fraction(109,210)
        energy.append(q);radii.append(2*E-1)
        half=list(map(int,previous.split(',')))
        linear.append(2*(Fraction(1,25)-Fraction(2*sum(half[i]*half[j] for i,j in edges),d*d)))
        inputs.append(' '.join(map(str,[d,*w,mask,pivot,a,b])))
    with tempfile.TemporaryDirectory() as temp:
        binary=Path(temp)/'verify'
        subprocess.run(['c++','-O2','-std=c++17',str(base/'verify_upper.cpp'),'-o',str(binary)],check=True)
        check=json.loads(subprocess.check_output([str(binary)],input='\n'.join(inputs)+'\n',text=True))
        probes={}
        for delta in (1,-1):
            adversarial=inputs.copy()
            idx=1694 if delta==1 else next(i for i,row in enumerate(cert)
                if 0<row[1]<13 and row[2]>=2 and radii[i]>Fraction(1,10))
            fields=list(map(int,adversarial[idx].split()))
            fields[-2]+=delta
            adversarial[idx]=' '.join(map(str,fields))
            fail=subprocess.run([str(binary)],input='\n'.join(adversarial)+'\n',text=True,capture_output=True)
            assert fail.returncode==1, 'altered endpoint witness was accepted'
            probes['increased_bottleneck' if delta==1 else 'decreased_nonlimiting_envelope']={'index':idx,'diagnostic':fail.stderr.strip()}
    from statistics import median
    result={'numbers_sha256':sha(args.numbers),'certificate_sha256':sha(args.certificate),
            'cpp_sha256':sha(base/'verify_upper.cpp'),'ordered_graph_edges':len(edges),
            **check,'minimum_radius':str(min(radii)),'maximum_radius':str(max(radii)),'median_radius':str(median(radii)),
            'minimizers':[i for i,v in enumerate(radii) if v==min(radii)],'maximizers':[i for i,v in enumerate(radii) if v==max(radii)],
            'strictly_larger_than_native_uniform':sum(v>Fraction(42,3025) for v in radii),
            'strictly_larger_than_individual_energy_slack':sum(r>l for r,l in zip(radii,linear)),
            'negative_controls':probes,
            'energy_equals_one_twenty_fifth':sum(q==Fraction(1,25) for q in energy),
            'radius_at_least_1_over_20':sum(v>=Fraction(1,20) for v in radii),
            'radius_at_least_2_over_25':sum(v>=Fraction(2,25) for v in radii),
            'radius_at_least_1_over_10':sum(v>=Fraction(1,10) for v in radii)}
    args.output.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))


if __name__=='__main__':main()
