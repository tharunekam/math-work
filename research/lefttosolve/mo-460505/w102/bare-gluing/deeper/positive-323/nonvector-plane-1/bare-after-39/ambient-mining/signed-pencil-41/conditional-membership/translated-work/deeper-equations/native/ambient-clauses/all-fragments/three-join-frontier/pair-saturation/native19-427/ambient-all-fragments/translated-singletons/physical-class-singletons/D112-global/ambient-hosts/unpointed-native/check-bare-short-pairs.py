"""Project actual signed short/short obstructions onto the W102 pivot-free D112 native instance."""
import argparse
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import combinations
import json,struct
from pathlib import Path

def main():
    parser=argparse.ArgumentParser()
    for f in ('pairs','catalogue','restamp','witness','output'):parser.add_argument(f,type=Path)
    a=parser.parse_args();j=json.loads(a.pairs.read_bytes());edges={tuple(p) for p in j['normalized_directions']}
    data=b''.join(struct.pack('<HH',x,y) for x,y in sorted(edges))
    if len(edges)!=2987 or sha256(data).hexdigest()!='84e53fc168d2735e7881004da657cd5deaf599157b874d7947ae659c76cabfe8':raise ValueError('wrong bare pairs')
    raw=a.catalogue.read_bytes()
    if sha256(raw).hexdigest()!='fb73a8560ce5b1c4831a50f2bb7119382bf6066cdee0ab20487f08fe51ab34d7':raise ValueError('wrong catalogue')
    rows=raw.decode().splitlines();axes=list(map(int,rows[0].split()));fixed=list(map(int,rows[1].split()));assert fixed[0]==len(fixed)-1
    prior={axes[i] for i in fixed[1:]};lost={(h,q) for g,h,q in json.loads(a.restamp.read_bytes())['dropped_group_rows']}
    n=int(rows[2]);records={};byshort=defaultdict(set);single=[];counts=Counter()
    for row in rows[3:3+n]:
        h,q,group,*cols=map(int,row.split());key=(h,q)
        if key in lost:continue
        s={axes[col] for i,col in enumerate(cols) if (q>>i)&1}
        assert len(s)==4;records[key]=s
        for i in s:byshort[i].add(key)
        bad=[p for p in combinations(sorted(s|prior),2) if p in edges]
        if bad:single.append((key,bad))
    assert len(records)==10454
    witnesses=json.loads(a.witness.read_bytes());shorts=set(witnesses['short_axes'])
    assert prior<=shorts and len(shorts)==58
    bad_positive=sorted(p for p in edges if p[0] in shorts and p[1] in shorts)
    physical_by={key:sorted([x for x in witnesses['native_marked_planes'] if key in x['marked']],key=lambda r:r['host']) for e in bad_positive for key in e}
    badrows={k for k,v in single};eligible=sorted(set(records)-badrows)
    attached=defaultdict(int);neighbors=defaultdict(set)
    for x,y in edges:neighbors[x].add(y);neighbors[y].add(x)
    for i,k in enumerate(eligible):
        for x in records[k]:attached[x]|=1<<i
    conflicts=0
    for i,k in enumerate(eligible):
        union=0
        for x in records[k]:
            for y in neighbors[x]:union|=attached[y]
        conflicts+=(union>>(i+1)).bit_count()
    # Count distinct row conflicts and capture original projective marks producing each
    # new obstruction for the previously independently verified 27-group partial packing.
    out={'bare_signed_pair_commit':'3cd0dfea54681c2c01386f7f1028967aa4256446','portable_pairs_commit':'273ebef3d36d96f2b9f4854719915227a6d1f3d4','pairs_sha256':sha256(data).hexdigest(),
         'previous_partial_witness_commit':'536facea79c12efcca4a3a088c89887ab35a081a','input_sha256':sha256(raw).hexdigest(),
         'old_baseline':len(records),'fixed_short_axes':sorted(prior),'fixed_short_conflicts':sorted(e for e in edges if set(e)<=prior),
         'individual_rejections':[[*key,bad] for key,bad in single],'remaining_individual_rows':len(records)-len(single),
         'distinct_marked_row_pairs_violating_at_least_one_bare_edge_in_remaining_rows':conflicts,
         'original_27_groups':witnesses['covered_groups'],'physical_27_short_conflicts':bad_positive,
         'source_planes_for_each_offending_short':{str(i):[[p['host'],p['quad']] for p in v] for i,v in physical_by.items()},
         'result':'The original partial packing remains eligible under these bare short/short pairs.' if not bad_positive else 'The original partial packing cannot extend under these newly certified bare short/short constraints.'}
    a.output.write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
    print(len(single),conflicts,len(bad_positive),bad_positive[:12],flush=True)
if __name__=='__main__':main()
