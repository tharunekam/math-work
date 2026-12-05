"""Combine later immutable PR head batches into the same query format as the historical index."""
from pathlib import Path
import argparse, gzip, hashlib, json, lzma

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('initial',type=Path)
parser.add_argument('output',type=Path)
parser.add_argument('batches',type=Path,nargs='+')
args=parser.parse_args()
origin=json.load(gzip.open(args.initial))
baseline=origin['baseline']
heads=[]
bits_by_pair={}
observed=set()
def add_head(n,sha,ds=None):
    if (n,sha) in observed:raise ValueError(f'repeated head {n}@{sha}')
    observed.add((n,sha))
    ds=ds or {}
    heads.append([n,sha,ds.get('proofs'),ds.get('reductions')])
for name in origin['checked']:
    add_head(*name.split('@'))
for r in origin['positives']:
    bits=sum(1 << i for i in set(r['prs']))
    assert bits>0 and bits.bit_length()<=len(heads)
    bits_by_pair[r['path'],r['blob']]=bits
del origin
for folder in args.batches:
    for f in sorted(folder.glob('*.json.gz')):
        d=json.load(gzip.open(f))
        assert d['baseline']==baseline
        offset=len(heads)
        for n,sha,ds in d['heads']:add_head(n,sha,ds)
        for p,b,m in d['paths']:
            mask=int(m,16)
            assert 0<mask.bit_length()<=len(d['heads'])
            bits_by_pair[p,b]=bits_by_pair.get((p,b),0)|(mask<<offset)
patterns=sorted(set(bits_by_pair.values()))
pi={v:i for i,v in enumerate(patterns)}
data={'schema':1,'baseline':baseline,'head_columns':['pr_number','commit','proofs_tree','reductions_tree'],
      'heads':heads,'patterns':[format(v,'x') for v in patterns],
      'paths':[[p,b,pi[v]] for (p,b),v in sorted(bits_by_pair.items())]}
with lzma.open(args.output,'wt',preset=3,encoding='utf-8') as out:json.dump(data,out,separators=(',',':'))
with lzma.open(args.output) as f:assert json.load(f)==data
print(json.dumps({'head_records':len(heads),'baseline_controls':sum(n=='main' for n,_,_,_ in heads),
   'immutable_pr_records':sum(n!='main' for n,_,_,_ in heads),'distinct_pr_numbers':len({n for n,*_ in heads if n!='main'}),
   'pairs':len(bits_by_pair),'patterns':len(patterns),'bytes':args.output.stat().st_size,
   'sha256':hashlib.sha256(args.output.read_bytes()).hexdigest()},indent=2))
