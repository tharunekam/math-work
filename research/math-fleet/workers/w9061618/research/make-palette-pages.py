"""Generate kernel proofs from the ordinal witness tape and the original color bank."""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path

ap = ArgumentParser(description=__doc__)
for arg in ('models', 'witnesses', 'bank', 'bank_codes', 'out'):
    ap.add_argument(arg,type=Path)
ap.add_argument('--page-size', type=int, default=256)
ap.add_argument('--start', type=int, default=0)
ap.add_argument('--count', type=int)
ap.add_argument('--name', default='E19Palette')
args=ap.parse_args()
assert args.name.isidentifier() and args.name.isascii()
assert args.page_size>0 and args.start>=0 and (args.count is None or args.count>0)
args.out.mkdir(exist_ok=True,parents=True)

def rows(xs):
    return '['+','.join(str(x) for x in xs)+']'

bank=[list(map(int,s.split())) for s in args.bank.read_text().splitlines()]
codes=[]
for i,line in enumerate(args.bank_codes.read_text().splitlines()):
    idx,code=map(int,line.split())
    assert idx==i and code>=0
    codes.append(code)
assert len(codes)==len(bank)
sentinel=2**39

def page(first,batch):
    name=args.name+str(first)
    referenced={}
    terms=[]
    for model,word in batch:
        if word==sentinel:
            verdict='.smaller'
        elif word>sentinel:
            global_index=word-sentinel-1
            assert sorted(model)==sorted(bank[global_index])
            i=referenced.setdefault(global_index,len(referenced))
            verdict=f'.table {i}'
        else:
            verdict=f'.five {word}'
        terms.append(f'  ({rows(model)},{verdict})')
    pairs=[f'  ({rows(bank[i])},{codes[i]})' for i in referenced]
    source='\n'.join(['import E19PaletteDecision','',f'namespace {name}',
        'open E19PaletteDecision','set_option maxRecDepth 120000','set_option maxHeartbeats 0',
        'def bank : List (List Nat × Nat) := [',',\n'.join(pairs),']',
        'def page : List (List Nat × Verdict) := [',',\n'.join(terms),']',
        'private theorem colors : bank.all (E19Packed.good 13) = true :=',
        '  E19Packed.Fast.all_good 13 bank (by decide +kernel)',
        'private theorem records : page.all (fun e => accepts (bank.map Prod.fst) e.1 e.2) = true := by',
        '  decide +kernel',
        'theorem covers : ∀ p ∈ page, Covered p.1 := cover_page colors records',
        '#print axioms covers',f'end {name}',''])
    (args.out/(name+'.lean')).write_text(source)
    return dict(module=name,first=first,records=len(batch),full_bank_indices=list(referenced),
                source_sha256=sha256(source.encode()).hexdigest())

pages=[]
batch=[]
with args.models.open() as models,args.witnesses.open('rb') as words:
    for i,line in enumerate(models):
        raw=words.read(5)
        assert len(raw)==5
        if i<args.start:continue
        if args.count is not None and i>=args.start+args.count:break
        if not batch:first=i
        batch.append((json.loads(line),int.from_bytes(raw,'little')))
        if len(batch)==args.page_size:
            pages.append(page(first,batch))
            batch=[]
    if batch:pages.append(page(first,batch))
    if args.count is None:assert not words.read(1)
assert pages
if args.count is not None:assert sum(p['records'] for p in pages)==args.count
(args.out/'palette-pages.json').write_text(json.dumps(pages,indent=2)+'\n')
print(len(pages),'pages',sum(p['records'] for p in pages),'source models')
