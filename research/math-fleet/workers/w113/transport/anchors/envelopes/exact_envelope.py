"""Exact maximum subweight mass at ordered graph energy at most 1/25."""
from fractions import Fraction
from pathlib import Path
import argparse
import hashlib
import json
import re
import statistics


def parse(path):
    source=path.read_text()
    matches=re.findall(r'⟨(\d+), #\[([\d, ]+)\], #\[([\d, ]+)\]⟩',source)
    return [(int(d),tuple(map(int,w.split(','))),tuple(map(int,s.split(',')))) for d,w,s in matches]


def solve(d,w,masks):
    vertices=[i for i,c in enumerate(w) if c]
    caps=[w[i] for i in vertices]
    n=len(caps);all_bits=(1<<n)-1
    neighbors=[sum(1<<k for k,j in enumerate(vertices) if masks[i]>>j&1) for i in vertices]
    masses=[0]*(all_bits+1);energy=[0]*(all_bits+1)
    best_num,best_den=0,1
    best=(0,13,0,1); feasible=0
    for subset in range(all_bits+1):
        if subset:
            bit=subset & -subset;i=bit.bit_length()-1; rest=subset-bit
            masses[subset]=masses[rest]+caps[i]
            energy[subset]=energy[rest]+2*caps[i]*masses[neighbors[i]&rest]
        budget=d*d-25*energy[subset]
        if budget<0:continue
        feasible+=1
        mass=masses[subset];others=all_bits^subset
        if mass*best_den>best_num:
            best_num,best_den=mass,1;best=(subset,13,0,1)
        while others:
            bit=others&-others;others-=bit;i=bit.bit_length()-1
            price=50*masses[neighbors[i]&subset]
            if price==0 or price*caps[i]<=budget:
                num,den=mass+caps[i],1;extra_num,extra_den=caps[i],1
            else:
                num,den=mass*price+budget,price;extra_num,extra_den=budget,price
            if num*best_den>best_num*den:
                best_num,best_den=num,den;best=(subset,vertices[i],extra_num,extra_den)
    subset,p,an,ad=best
    mask=sum(1<<i for k,i in enumerate(vertices) if subset>>k&1)
    u=[Fraction(w[i]) if mask>>i&1 else Fraction(0) for i in range(13)]
    if p<13:u[p]=Fraction(an,ad)
    assert sum(u)==Fraction(best_num,best_den) and all(0<=a<=b for a,b in zip(u,w))
    cost=sum(u[i]*u[j] for i in range(13) for j in range(13) if masks[i]>>j&1)
    assert 25*cost<=d*d
    radius=2*sum(u)/d-1
    return {'full_mask':mask,'pivot':p,'pivot_numerator_units':str(Fraction(an,ad)),
            'mass':str(sum(u)/d),'ordered_energy':str(cost/d**2),'radius':str(radius),
            'cap_subsets':all_bits+1,'feasible_full_subsets':feasible}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('numbers',type=Path);parser.add_argument('bridge',type=Path);parser.add_argument('output',type=Path)
    parser.add_argument('--table',type=Path,help='write the compact saturated-mask and pivot certificates')
    args=parser.parse_args();anchors=parse(args.numbers)
    masks=list(map(int,re.search(r'^def masks .*? := #\[([\d, ]+)\]',args.bridge.read_text(),re.M)[1].split(',')))
    assert len(anchors)==1776 and len(masks)==13 and all(not (masks[i]>>i&1) and all((masks[i]>>j&1)==(masks[j]>>i&1) for j in range(13)) for i in range(13))
    rows=[];base=[]
    for index,(d,w,s) in enumerate(anchors):
        assert len(w)==13 and sum(w)==d and len(s)==13 and 2*sum(s)==d
        row=solve(d,w,masks);row['anchor']=index;rows.append(row)
        q=sum(s[i]*s[j] for i in range(13) for j in range(13) if masks[i]>>j&1)
        base.append(2*(Fraction(1,25)-Fraction(q,d*d)))
    radii=[Fraction(t['radius']) for t in rows]
    dump={'source_sha256':hashlib.sha256(args.numbers.read_bytes()).hexdigest(),'bridge_sha256':hashlib.sha256(args.bridge.read_bytes()).hexdigest(),
          'ordered_energy_limit':'1/25','anchors':len(rows),'radii_are_after_doubling_total_variation':True,
          'minimal_radius':str(min(radii)),'maximum_radius':str(max(radii)),'median_radius':str(statistics.median(radii)),
          'minimizing_anchor_indices':[i for i,r in enumerate(radii) if r==min(radii)],
          'maximizing_anchor_indices':[i for i,r in enumerate(radii) if r==max(radii)],
          'strictly_improve_individual_linear_radius':sum(a>b for a,b in zip(radii,base)),
          'factor_over_native_uniform_radius':str(min(radii)/Fraction(42,3025)),
          'cap_subsets_visited':sum(row['cap_subsets'] for row in rows),
          'feasible_full_subsets':sum(row['feasible_full_subsets'] for row in rows),
          'witnesses':rows}
    args.output.write_text(json.dumps(dump,separators=(',',':'))+'\n')
    if args.table:
        lines=['full_mask\tpivot\tnumerator\tdenominator']
        for row in rows:
            pivot=Fraction(row['pivot_numerator_units'])
            lines.append('\t'.join(map(str,[row['full_mask'],row['pivot'],pivot.numerator,pivot.denominator])))
        args.table.write_text('\n'.join(lines)+'\n')
    print({k:v for k,v in dump.items() if k!='witnesses'},flush=True)


if __name__=='__main__':main()
