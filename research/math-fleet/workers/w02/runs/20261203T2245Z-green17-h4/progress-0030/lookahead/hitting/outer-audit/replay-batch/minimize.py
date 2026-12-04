"""Drop unused signed guards by exact replay of immutable original-formula proof tapes."""
from pathlib import Path
import json,time,struct,hashlib
from verify import ROOT,Verify
pack=ROOT/'batch-0018';idx=json.loads((pack/'index.json').read_text())
snap=ROOT.parent/idx['frozen_snapshot'];obs=json.loads((snap/'obligations.json').read_text())
blob=(pack/'original-geometric.bin').read_bytes();ver=Verify()
def works(c,raw):
    try:ver.check(c,raw);return True
    except (AssertionError,IndexError,struct.error):return False
out=[];ofs=0;start=time.monotonic();attempts=0
for ent in idx['entries']:
    n=ent['bytes'];proof=blob[ofs:ofs+n];ofs+=n
    guard=list(obs[ent['ledger_index']]['cube']);old=guard[:]
    if time.monotonic()-start>50:break
    # Prefer eliminating fixed earlier-blue choices; retain only if exact original tape demands them.
    for lit in sorted(guard,key=lambda x:(x>0,old.index(x))):
        trial=[g for g in guard if g!=lit];attempts+=1
        if works(trial,proof):guard=trial
    assert works(guard,proof)
    out.append({'ledger_index':ent['ledger_index'],'original_width':len(old),'guard':guard,'offset':ofs-n,'bytes':n})
assert len(outs:={r['ledger_index'] for r in out})==len(out)
sets=[set(r['guard']) for r in out]
subsumed=[i for i,row in enumerate(obs) if any(s.issubset(row['cube']) for s in sets)]
new=[i for i in subsumed if i not in {r['ledger_index'] for r in idx['entries']}]
meta={'proof_blob_sha256':idx['blob_sha256'],'cases':out,'subsumed_ledger_indices':subsumed,'additional_indices':new,
      'attempted_drops':attempts,'seconds':time.monotonic()-start}
(ROOT/'guard-minimized.json').write_text(json.dumps(meta,separators=(',',':'))+'\n')
print({'cases':len(out),'attempts':attempts,'min_old':min(r['original_width'] for r in out),'min_new':min(map(len,sets)),
       'dropped':sum(r['original_width']-len(r['guard']) for r in out),'extra':len(new),'new_indices':new,'seconds':meta['seconds']})
