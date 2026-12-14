"""Authenticate historical source/receipt ZIPs; never interpret this as new Lean execution."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import tarfile
import zipfile

h = lambda b: hashlib.sha256(b).hexdigest()

def audit(zs):
    srczip=zs['gpath-source'];assert srczip.namelist()==['source.tar.gz']
    t=tarfile.open(fileobj=io.BytesIO(srczip.read('source.tar.gz')),mode='r:gz')
    src={}
    for member in t:
     if member.isdir(): assert member.name in ('.','./');continue
     name=member.name.removeprefix('./')
     assert member.isfile() and re.fullmatch(r'[A-Za-z0-9_.-]+',name),name
     assert name not in src,name
     src[name]=t.extractfile(member).read()
    plan=json.loads(src['plan.json']);ph=h(src['plan.json'])
    assert ph=='bee1b4bfe3f53a1c6efe602e999adccbc6034e01791b0fa15a16a019d4efe10a'
    assert set(src)=={n+'.lean' for n in plan['sources']}|{'plan.json'}
    for n,sha in plan['sources'].items():assert h(src[n+'.lean'])==sha,n
    assert plan['leaves']==727
    nodes=sum(plan['shards'],[])+plan['final'];assert len(nodes)==len(set(nodes))==1453
    identity={'event':'f3cf526450479c738223ebe74b4e9262641d5741','run':'47996453890','kind':'real','plan':ph,'compiler':'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'}
    allchecks={};stats=[]
    for i,nodes in enumerate(plan['shards']):
     z=zs['gpath-shard-'+str(i)+'-reports'];q=json.loads(z.read('real/checks.json'));assert {k:q[k] for k in identity}==identity
     expected={'GPRealBase'}|{'GPReal'+n for n in nodes};assert set(q['checks'])==expected
     warnings=0;warned=[]
     for n,c in q['checks'].items():
      b=z.read('real/'+n+'.log');s=b.decode()
      assert c['exit']==0 and c['source_sha256']==plan['sources'][n] and c['output_sha256']==h(b),n
      assert not re.search(r'sorryAx|declaration uses .sorry.|error:',s),n
      wc=s.count('warning:')
      warnings+=wc
      if wc:warned.append([n,wc])
      if n in allchecks:assert allchecks[n]==c
      allchecks[n]=c
     stats.append({'shard':i,'checks':len(q['checks']),'warning_count':warnings,'warning_modules':len(warned),'example':warned[:1]})
    z=zs['gpath-real-theorem'];q=json.loads(z.read('checks.json'));assert {k:q[k] for k in identity}==identity
    expected={'GPReal'+n for n in plan['final']}|{'GPHeavyPath','Fresh'};assert set(q['checks'])==expected
    freshsrc=b'import GPHeavyPath\n#check GPathReal.heavy_path_sparse_half\n#print axioms GPathReal.heavy_path_sparse_half\n'
    for n,c in q['checks'].items():
     b=z.read(n+'.log');assert c['exit']==0 and c['output_sha256']==h(b),n
     assert c['source_sha256']==(h(freshsrc) if n=='Fresh' else plan['sources'][n]),n
     assert not re.search(r'sorryAx|declaration uses .sorry.|error:',b.decode()),n
     allchecks[n]=c
    f=json.loads(z.read('fresh-theorem.json'));assert {k:f[k] for k in identity}==identity
    assert f['leaves']==727 and f['splits']==726 and set(f['axioms'])=={'Classical.choice','Quot.sound','propext'}
    assert f['fresh_output'].encode()==z.read('Fresh.log')
    realnames={'GPRealBase','GPHeavyPath'}|{'GPReal'+n for n in sum(plan['shards'],[])+plan['final']}
    assert set(allchecks)==realnames|{'Fresh'} and len(realnames)==1455
    for n in realnames: assert not re.search(r'\b(sorry|admit|axiom)\b',src[n+'.lean'].decode()),n
    leaf=0;split=0
    for n in realnames-{'GPRealBase','GPHeavyPath'}:
     imports=re.findall(r'^import\s+(\w+)',src[n+'.lean'].decode(),flags=re.M)
     assert set(imports)<=realnames,(n,imports)
     if imports==['GPRealBase']:leaf+=1
     else: split+=1
    return {'historical_authenticated':True,'independent_kernel_replay_performed':False,'historical_warning_as_error':False,'source_zip_sha256':'aef356bc3f74a345701da93e538f118bcf61b6b0cb3e0880f7d5894ac0e40593','original_plan_sha256':ph,'historical_identity':identity,'all_source_count':len(plan['sources']),'all_source_bytes':sum(len(b) for n,b in src.items() if n.endswith('.lean')),'real_source_count':len(realnames),'real_source_bytes':sum(len(src[n+'.lean']) for n in realnames),'unique_checked_modules_excluding_fresh':len(realnames),'leaf_count':leaf,'split_count':split,'shard_stats':stats,'final_join_count':len(plan['final']),'final_checks':len(q['checks']),'endpoint_warning_count':zs['gpath-real-theorem'].read('GPHeavyPath.log').decode().count('warning:'),'endpoint_sha256':plan['sources']['GPHeavyPath'],'base_sha256':plan['sources']['GPRealBase'],'axioms':f['axioms'],'source_forbidden_tokens':[]}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("zip_directory", type=Path)
    args = cli.parse_args()
    here = Path(__file__).resolve().parent
    metadata = json.loads((here / "artifacts.json").read_bytes())
    archives = {}
    for item in metadata["artifacts"]:
        if item["role"] == "shard_objects":
            continue
        data = (args.zip_directory / (item["name"] + ".zip")).read_bytes()
        assert len(data) == item["size_in_bytes"], item["name"]
        assert h(data) == item["sha256"], item["name"]
        archives[item["name"]] = zipfile.ZipFile(io.BytesIO(data))
    summary = audit(archives)
    expected = json.loads((here / "authentication.json").read_bytes())
    assert summary == expected
    print(json.dumps(summary, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
