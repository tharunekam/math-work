"""Check source coverage, .olean links and the end-to-end theorem verdict of the split run."""
from pathlib import Path
import re,json
from run import p,split,core,cutbody,pure_source,bridge_source,bridge,frozen,prefix,op,cl,stand,items,trail,save,sha
assert split
path=lambda name, ext:p/(name+ext)
records={f.name.removesuffix('-receipt.json'):json.loads(f.read_text()) for f in p.glob('*-receipt.json')};checked=[];rs=[]
def inspect(name, expected, deps):
 r=records[name];src=path(name,'.lean').read_bytes();obj=path(name,'.olean').read_bytes();log=path(name,'.log').read_bytes();assert r['name']==name and r['exit']==0 and r['source_sha256']==sha(src)==sha(expected) and r['olean_sha256']==sha(obj) and r['log_sha256']==sha(log) and r['standalone_sha256']==sha(stand)
 assert r['imported_private_olean_sha256']=={n:sha(path(n,'.olean').read_bytes()) for n in deps}
 assert not re.search(rb'(error:|declaration uses `sorry`|declaration uses \'sorry\')',log)
 checked.append({'module':name,'source_sha256':sha(src),'olean_sha256':sha(obj),'receipt_sha256':sha(path(name,'-receipt.json').read_bytes()),'dependencies':deps});rs.append(r);return log
inspect('PureCut',pure_source,[])
k=0;previous='PureCut';block_data=[]
for name in sorted(n for n in records if re.fullmatch('HitFrom[0-9]{3}To[0-9]{3}',n) and records[n]['exit']==0):
 r=records[name];lo,hi=r['checked_first_chunk'],r['checked_last_chunk'];assert lo==k and name==f'HitFrom{lo:03}To{hi:03}';body=b''.join(items[lo:hi+1]);inspect(name,f'import {previous}\n'.encode()+op+body+cl,[previous]);k=hi+1;previous=name;block_data.append(body)
br='BridgeShell' in records and records['BridgeShell']['exit']==0
if br:inspect('BridgeShell',bridge_source,['PureCut'])
final='EightFinal' in records and records['EightFinal']['exit']==0;axioms=None
if final:
 assert br and k==221
 log=inspect('EightFinal',f'import {previous}\nimport BridgeShell\n'.encode()+op+trail,[previous,'BridgeShell']).decode().strip();m=re.fullmatch(r"'GreenHitting.eight_excluded' depends on axioms: \[([^\]]+)\]",log);assert m;axioms=m.group(1).split(', ');assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
assert stand==frozen+cutbody+bridge+op+b''.join(items)+trail
assert b''.join(block_data)==b''.join(items[:k])
out={'actual_chunks_kernel_verified':k,'of':221,'checked_through':previous,'split_common_checker_verified':True,'original_CNF_bridge_split_kernel_verified':br,'final_conditional_eight_modular_kernel_verified':final,'original_single_file_kernel_verified':False,'full_H4_proved':False,'official_H4_check':False,'final_axioms':axioms,'full_original_source_sha256':sha(stand),'all_original_declaration_bodies_preserved':True,'coverage':[{'canonical_segment':'original CNF bridge after import line','module':'BridgeShell','sha256':sha(frozen[len(prefix):])},{'canonical_segment':'positive-hitting and cut checker','module':'PureCut','sha256':sha(cutbody)},{'canonical_segment':'original CNF to hitting assumptions','module':'BridgeShell','sha256':sha(bridge)},{'canonical_segment':'221 original chunk declaration bodies','module':'ordered proof group modules','sha256':sha(b''.join(items))},{'canonical_segment':'eight-red theorem and final axiom audit','module':'EightFinal','sha256':sha(trail)}],'verified_group_time_seconds':round(sum(d['checker_seconds'] for d in rs),3),'peak_group_RSS_KiB':max(d['peak_aggregate_RSS_KiB'] for d in rs),'verified_modules':checked};save(p/'chain-audit.json',out);print({k:v for k,v in out.items() if k not in ['coverage','verified_modules']})
