"""Extend the four-table signed native domains by the next two masks and portable mixed-host proofs."""
from base64 import b64decode
from hashlib import sha256
import json
from pathlib import Path
import runpy
from zlib import decompress


def read(path):return json.loads(path.read_bytes())


def signed_input(a):
    here=Path(__file__).resolve().parent
    core=runpy.run_path(str(here/'global-packing.py'))
    driver,spec,labels,old_options,old_index,old_rules,physical,base,excluded=core['signed_input'](a)
    heads=[('implication','6b8ec3da2231437b516d1f50e6db60ea2349bbc1c841fcc816dc4c51cc83c382'),
           ('conditional','f4aa19bfb7839cd158ce3c42fa5ebf49d3b288869494422f3f39c2e2b1174ff2')]
    masks=[]
    for name,sha in heads:
        data=read(a.shortdomain/(name+'-forbidden-sums.json'))
        bitmap=decompress(b64decode(data['bitmask_zlib_base64'],validate=True))
        if sha256(bitmap).hexdigest()!=sha:raise ValueError('Wrong signed mask')
        masks.append(bitmap)
    banned=bytes(x|y for x,y in zip(*masks))
    def reject(d,s):
        pos=d*2187+s;return banned[pos//8]&(1<<(pos%8))
    groups=[read(a.clauses/'forbidden-conjunctions.json')['clauses'],read(a.clauses/'minimized-deeper-bank.json')['forbidden_conjunctions'],
            read(a.expanded)['forbidden_conjunctions'],read(here/'strong-four-host-clauses.json')['clauses'],
            [read(here/'four-portable-clause.json')]]
    rules=sorted({tuple(sorted(tuple(f)for f in row['required_extra_projective_defects']))for gp in groups for row in gp})
    atoms={f:k for k,f in enumerate(sorted({f for c in rules for f in c}))}
    rule_masks=[sum(1<<atoms[x]for x in c)for c in rules]
    g=runpy.run_path(str(a.algebra));neg=g['NEG']
    options=[];indexes=[];physical={}
    for i,old in enumerate(old_options):
        group=[];idx={}
        hole=spec['holes'][i]
        for oldrow in old:
            ns,T,sec,v,a0,oldsign=oldrow
            first=spec['line'](hole,a0)&~(1<<a0);second=spec['line'](a0,v)&~(1<<v)
            addresses=[[labels[x]for x in spec['names'](s)] for s in (first,second,T)]
            live=[]
            for sid,_ in oldsign:
                sa,sv=divmod((sid-1)%4,2)
                sums=[neg[labels[a0]]if sa else labels[a0],neg[labels[v]]if sv else labels[v],0]
                local={d:s for dirs,s in zip(addresses,sums) for d in dirs}
                if any(reject(d,s)for d,s in local.items()):continue
                signature=sum(1<<atoms[x]for x in local.items() if x in atoms)
                if any(signature&m==m for m in rule_masks):continue
                live.append((sid,signature));idx[sid]=len(group)
                if a.physical:physical[i,sid]=local
            if live:group.append((ns,T,sec,v,a0,tuple(live)))
        options.append(group);indexes.append(idx)
    for u in (52,484):excluded|=1<<labels.index(u)
    return driver,spec,labels,options,indexes,rule_masks,physical,base,excluded
