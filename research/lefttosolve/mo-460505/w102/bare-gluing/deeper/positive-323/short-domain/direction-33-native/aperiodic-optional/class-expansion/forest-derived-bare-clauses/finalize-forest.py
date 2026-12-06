#!/usr/bin/env python3
"""Assemble immutable, independently reproducible bare signed obstructions from a finite W102 leaf snapshot."""
import argparse
import collections
import hashlib
import json
from pathlib import Path

def canonical(group):
    return frozenset(tuple(p) for p in group)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('work','previous','out'):p.add_argument(n,type=Path)
    p.add_argument('--external',type=Path,action='append',default=[])
    args=p.parse_args();work=args.work
    expected=set()
    for n in ('hosted-ls.txt','local-ls.txt'):
        for row in (work/n).read_text().splitlines():
            meta,path=row.split('\t')
            if path.endswith('.json'):expected.add(meta.split()[2])
    observed=set()
    for n in ('capacity.observed','fetched.observed'):observed.update((work/n).read_text().split())
    assert expected==observed,('Incomplete source snapshot',len(expected-observed))
    leaves={}
    for fname in ('capacity.jsonl','fetched.jsonl'):
        for raw in (work/fname).read_text().splitlines():
            r=json.loads(raw);assert r['blob'] in observed
            key=r['blob'],r['fragment'],json.dumps(r['trace'],separators=(',',':'))
            leaves[key]=r
    collected=work/'all-capacity.jsonl'
    collected.write_text(''.join(json.dumps(leaves[k],separators=(',',':'))+'\n' for k in sorted(leaves)))
    if not (work/'all-positive.jsonl').exists():
        print(json.dumps({'source_blobs':len(observed),'positive_capacity_traces':len(leaves),'next':'mine all-capacity.jsonl into all-positive.jsonl'}));return
    all_records=[json.loads(s) for s in (work/'all-positive.jsonl').read_text().splitlines()]
    by_clause={canonical(r['extra_signed_families']):r for r in all_records}
    unique={q for q in by_clause if not any(other<q for other in by_clause)}
    baseline={canonical(r['extra_signed_families']) for r in json.loads(args.previous.read_text())['records']}
    overlaps=[]
    for file in args.external:
        doc=json.loads(file.read_bytes())
        rows=next(v for v in doc.values() if isinstance(v,list) and v and isinstance(v[0],dict) and 'signs' in v[0])
        ext={canonical(row['signs']) for row in rows}
        overlaps.append({'file':file.name,'sha256':hashlib.sha256(file.read_bytes()).hexdigest(),'clauses':len(ext),'identical':sorted(sorted(q) for q in unique & ext),
          'strictly_implied_by_external':sorted(sorted(q) for q in unique if any(e<q for e in ext))})
    histogram=collections.Counter(map(len,unique))
    result={'specimen':323,'scope':'Bare conditional signed conjunctions, independently of the D(1297)=33 native forest used for discovery.',
      'source_snapshot':'df80e3f6f108db940caedbc3af32a463129d41ba','source_json_blobs':len(observed),'positive_capacity_traces':len(leaves),
      'reconstructed_minimal_traces':len(all_records),'antichain_size':len(unique),'arities':dict(sorted(histogram.items())),
      'previous_first_twelve_included':len(baseline&unique),'previous_first_twelve_implied_or_included':sum(any(q<=b for q in unique) for b in baseline),
      'external_signed_comparison':overlaps,'source_mask_sha256':'956a754fee963bbf01c4795194cee9f7db2570009b4dff1a2ea230b5ddf9c7ae',
      'source_signed_rules_sha256':'6f669655fce3f1935e41b97f2fd69005d4f44b7aad37e4c705a05d677fde8fc2',
      'records':[by_clause[q] for q in sorted(unique,key=lambda z:(len(z),sorted(z)))]}
    args.out.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='records'}))
if __name__=='__main__':main()
