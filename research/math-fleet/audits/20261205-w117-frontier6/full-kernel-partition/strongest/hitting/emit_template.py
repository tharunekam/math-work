"""Adapt the original W117 AP checker to the shortest certified interval and bind each numerical cut."""
from pathlib import Path
import json,hashlib,gzip,subprocess,sys,zipfile,re
D=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
def emit(lo,hi):
 n=hi-lo+1;tag=f'{lo}-{hi}';record=json.loads((D/'outputs'/(tag+'.json')).read_bytes());raw=gzip.decompress((D/'outputs'/(tag+'.u16.gz')).read_bytes());assert sha(raw)==record['raw_sha256'] and record['exit']==20
 destin=D/('template'+str(n));destin.mkdir(exist_ok=True);src=D/'original_generate.py';s=src.read_text().replace('GreenAP256',f'GreenAP{n}')
 old=bytes.fromhex('64a3ff0141a4d6f70b41de8fb1c509c39d24e00bcd7079e9730ad57a4800ad8b').hex();s=s.replace(old,sha(raw)).replace('seeds=(241,228,209,145,170,183,184,149)','seeds='+repr(tuple(record['seed_0based'])))
 s=s.replace('for d in range(1,16) for a in range(256-16*d)',f'for d in range(1,{(n-1)//16+1}) for a in range({n}-16*d)').replace('a+256*(d-1)',f'a+{n}*(d-1)')
 v=record['verified'];nodes=v['nodes'];edges=sum(n-16*d for d in range(1,(n-1)//16+1));s=s.replace('len(edges)==1920 and len(words)==201363',f'len(edges)=={edges} and len(words)=={nodes}')
 s=s.replace('{"depth":21,"branch":45033,"forced":102933,"conflict":53397}',repr(dict(depth=v['depth'],branch=v['branch_nodes'],forced=v['forced_nodes'],conflict=v['conflicts'])))
 (destin/'generate.py').write_text(s);(destin/'template.u16').write_bytes(raw)
 core=(D/'original_APCore.lean').read_text().replace('256',str(n));(destin/'APCore.lean').write_text(core)
 subprocess.run([sys.executable,str(destin/'generate.py'),str(destin/'template.u16'),str(destin),'--limit','192','--shards','16'],check=True)
 data=json.loads((destin/'partition.json').read_bytes());assert data['root_cut']+1==data['chunk_count'] and data['consumed_words']==nodes
 frac=[];source_ids=[]
 split=(D/'original_split_numeric.py').read_text();cut=split[split.index('def declarations(src):'):split.index('def compile_modules(names):')].replace('GreenAP256',f'GreenAP{n}');ns={'re':re};exec(cut,ns)
 full=destin/'staged';full.mkdir(exist_ok=True)
 for name in ['APCore','APStates','APJoined']:
  (full/(name+'.lean')).write_bytes((destin/(name+'.lean')).read_bytes())
 for i in range(16):
  nm=f'APShard{i:02}';src=(destin/(nm+'.lean')).read_text();blocks,fac=ns['parts'](nm,src)
  for m,txt in blocks.items():(full/(m+'.lean')).write_text(txt);frac.append(m)
  (full/(nm+'.lean')).write_text(fac);frac.append(nm);source_ids.extend(k for k,_ in ns['declarations'](src))
 assert sorted(source_ids)==list(range(data['chunk_count']))
 mods=['APCore','APStates',*frac,'APJoined'];manifest=dict(window=n,lower=lo,upper=hi,original_cells=[x+lo for x in record['seed_0based']],normalized_seed=record['seed_0based'],binary=sha(raw),dynamic_core_sha256=sha(core.encode()),checked_preorder_nodes=nodes,generated_cut_count=data['chunk_count'],modules=mods,source_sha256={m:sha((full/(m+'.lean')).read_bytes()) for m in mods})
 (destin/'staged-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
 with zipfile.ZipFile(destin/'staged-sources.zip','w',zipfile.ZIP_DEFLATED,7) as z:
  for m in mods:z.writestr(m+'.lean',(full/(m+'.lean')).read_bytes())
  for fn in ['staged-manifest.json','partition.json','generate.py']:z.writestr(fn,(destin/fn).read_bytes())
 print(n,len(mods),nodes,data['chunk_count'],flush=True)
if __name__=='__main__':emit(*map(int,sys.argv[1:3]))
