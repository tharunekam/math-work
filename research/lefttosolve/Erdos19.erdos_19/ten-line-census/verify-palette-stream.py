"""Independently check every stored five-color witness and original color-bank reference."""
import argparse
from hashlib import sha256
from itertools import combinations, zip_longest
import json
from pathlib import Path

parser=argparse.ArgumentParser(description=__doc__)
for n in ('models','tape','bank','identity','receipt'):
    parser.add_argument(n,type=Path)
args=parser.parse_args()
ident=json.loads(args.identity.read_bytes())
rank=ident['rank']
assert rank in (10,11)
def digest(p):
    with p.open('rb') as f:
        return sha256_stream(f)
def sha256_stream(f):
    value=sha256()
    while chunk:=f.read(1024*1024):value.update(chunk)
    return value.hexdigest()
assert digest(args.models)==ident['model_stream_sha256']
assert digest(args.tape)==ident['witness_tape_sha256']
assert digest(args.bank)==ident['bank_sha256']
bank=[tuple(sorted(map(int,line.split()))) for line in args.bank.open()]
assert len(set(bank))==len(bank)
references=set()
counts={'smaller_support':0,'five_colorable':0,'checked_bank':0}
profiles={}
sentinel=1<<39
total=0
with args.models.open('rb') as models,args.tape.open('rb') as tape:
    for row,word in zip_longest(models,iter(lambda:tape.read(5),b'')):
        assert row is not None and word is not None and len(word)==5
        masks=json.loads(row);code=int.from_bytes(word,'little')
        assert len(masks)==rank and len(set(masks))==rank
        occupied=0
        sizes=[]
        for m in masks:
            assert isinstance(m,int) and 0<m<4096
            occupied|=m
            sizes.append(m.bit_count())
        assert all(3<=s<=5 for s in sizes) and sum(s*(s-1)//2-1 for s in sizes)<=23
        assert all((a&b).bit_count()<=1 for a,b in combinations(masks,2))
        profile=','.join(str(sizes.count(size)) for size in (3,4,5))
        profiles[profile]=profiles.get(profile,0)+1
        if code==sentinel:
            assert occupied.bit_count()<12
            counts['smaller_support']+=1
        elif code>sentinel:
            assert occupied==4095
            index=code-sentinel-1
            assert 0<=index<len(bank) and index not in references
            assert tuple(sorted(masks))==bank[index]
            references.add(index);counts['checked_bank']+=1
        else:
            assert occupied==4095 and code>>3*rank==0
            groups=[0]*5
            for j,m in enumerate(masks):
                c=(code>>(3*j))&7
                assert c<5 and groups[c]&m==0
                groups[c]|=m
            counts['five_colorable']+=1
        total+=1
assert total==ident['models'] and references==set(range(len(bank)))
assert all(v==ident[k] for k,v in counts.items())
result={'rank':rank,'models':total,'witnesses':counts,'profile_counts':profiles,
        'model_sha256':ident['model_stream_sha256'],'tape_sha256':ident['witness_tape_sha256'],
        'bank_sha256':ident['bank_sha256'],'all_rows_legal':True,
        'all_bank_indices_seen_exactly_once':True}
args.receipt.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,sort_keys=True))
