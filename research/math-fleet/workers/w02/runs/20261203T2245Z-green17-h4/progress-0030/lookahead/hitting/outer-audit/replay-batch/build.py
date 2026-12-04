"""Budgeted replay of affordable actual outer-frontier regions, with original-only certificate extraction."""
import hashlib,json,re,subprocess,tempfile,time,zlib
from pathlib import Path
from verify import ROOT,HIT,CNF,Verify
frozen='snapshot-0015';snap=ROOT.parent/frozen;ledger=json.loads((snap/'obligations.json').read_text())
left=set(json.loads((snap/'original-unit-report.json').read_text())['remaining_indices'])
rank=[]
for k,r in enumerate(ledger):
    if k not in left or r['evidence']!='external-UNSAT-status':continue
    src=(HIT/'continue-six'/r['source_log']).read_text()
    ns=re.findall(r'^seconds .*? nodes (\d+) ',src,re.M)
    rank.append((int(ns[-1]) if ns else 0,k))
rank.sort()
dest=ROOT/'batch-0018';assert not dest.exists();dest.mkdir()
v=Verify();raw=bytearray();entries=[];t=time.monotonic();attempted=0;skips={}
with tempfile.TemporaryDirectory(dir=ROOT) as d:
    tmp=Path(d);cf=tmp/'cube.txt';tree=tmp/'hitting-certificate.bin'
    for estimated,k in rank:
        if estimated>5000 or time.monotonic()-t>65:break
        cf.write_text(' '.join(map(str,ledger[k]['cube']))+'\n')
        start=time.monotonic()
        proc=subprocess.run([str(HIT/'hitting-tree'),str(CNF),'1','cube',str(cf)],cwd=tmp,capture_output=True)
        attempted+=1
        if proc.returncode!=20:skips[str(k)]=f'exit {proc.returncode}';continue
        data=tree.read_bytes()
        if len(data)>15000 or len(raw)+len(data)>240000:skips[str(k)]='per-case or batch byte budget';continue
        assert not proc.stderr and proc.stdout.splitlines()[-1]==b'UNSAT'
        stats=v.check(ledger[k]['cube'],data);raw.extend(data)
        entries.append({'ledger_index':k,'bytes':len(data),'proof_stats':stats})
out=dest/'original-geometric.bin';out.write_bytes(raw)
meta={'original_formula_sha256':hashlib.sha256(CNF.read_bytes()).hexdigest(),'frozen_snapshot':frozen,
      'obligations_sha256':hashlib.sha256((snap/'obligations.json').read_bytes()).hexdigest(),
      'blob_sha256':hashlib.sha256(raw).hexdigest(),'raw_bytes':len(raw),'deflate_bytes':len(zlib.compress(raw,9)),
      'original_refutations':len(entries),'attempted':attempted,'skipped':skips,'entries':entries}
(dest/'index.json').write_text(json.dumps(meta,separators=(',',':'))+'\n')
print({k:v for k,v in meta.items() if k not in ('entries','skipped')})
