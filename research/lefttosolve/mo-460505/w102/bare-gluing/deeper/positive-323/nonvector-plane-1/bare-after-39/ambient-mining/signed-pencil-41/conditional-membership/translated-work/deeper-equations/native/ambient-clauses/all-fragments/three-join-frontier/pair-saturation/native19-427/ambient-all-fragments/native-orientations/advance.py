"""Advance exactly one of the two native-19 choices implied by D(112)=1637."""
import base64
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import time
from urllib.error import HTTPError,URLError
import zlib

HERE=Path(__file__).resolve().parent
REPO=Path.cwd().resolve()
PAIRS=next(p for p in HERE.parents if p.name=='pair-saturation')
PRIOR=PAIRS/'native19-425'
SCOPE='specimen323-native19-two-D112-1637-orientations'
def module(tag,file):
    spec=importlib.util.spec_from_file_location(tag,file);obj=importlib.util.module_from_spec(spec);spec.loader.exec_module(obj);return obj
def encode(obj):return (json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
def digest(val):return sha256(val).hexdigest()
def cmd(cwd,*args,allowed=(0,)):
    run=subprocess.run(list(map(str,args)),cwd=cwd,text=True,capture_output=True)
    print(run.stdout,run.stderr,flush=True)
    if run.returncode not in allowed:raise RuntimeError(f'{args[0]}: {run.returncode}')
    return run.returncode,run.stdout
def save(api,area,path,content):
    assert path.is_relative_to(area)
    assert re.fullmatch(r'stage-[0-9]{3}/(result\.json|[a-f0-9]{64}-[0-9]{3}\.json)',str(path.relative_to(area)))
    for i in range(10):
        old=api.remote(path)
        if old is not None:assert old==content;return
        try:api.api(path,{'branch':api.BRANCH,'message':f'mo-460505: preserve {area.name} native closure {path.relative_to(area)}','content':base64.b64encode(content).decode()})
        except HTTPError as e:
            if e.code not in (409,422,429,500,502,503,504):raise
        except (TimeoutError,URLError):pass
        old=api.remote(path)
        if old is not None:assert old==content;return
        time.sleep(min(8,i+1))
    raise RuntimeError('unconfirmed scientific write')
def packed(api,area,folder,raw):
    compressed=zlib.compress(raw,9);h=digest(raw);names=[]
    for i in range(0,len(compressed),128000):
        n=len(names);name=f'{h}-{n:03d}.json';names.append(name)
        save(api,area,folder/name,encode({'part':n,'sha256':h,'zlib_base64':base64.b64encode(compressed[i:i+128000]).decode()}))
    return {'sha256':h,'bytes':len(raw),'parts':names}
def restore(api,folder,spec):
    data=[]
    for i,name in enumerate(spec['parts']):
        assert name==f"{spec['sha256']}-{i:03d}.json"
        part=json.loads(api.remote(folder/name));assert part['sha256']==spec['sha256'] and part['part']==i
        data.append(base64.b64decode(part['zlib_base64'],validate=True))
    raw=zlib.decompress(b''.join(data));assert len(raw)==spec['bytes'] and digest(raw)==spec['sha256'];return raw
def prepare(w,row,bootstrap):
    cmd(REPO,sys.executable,bootstrap.MEM/'prepare-membership-ledger.py',REPO,w)
    cmd(REPO,sys.executable,bootstrap.BANK/'decode-native-59984.py',bootstrap.BANK/'native-59984-physical.json',w/'native.bin')
    native=(w/'native.bin').read_bytes()
    assert digest(native)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    selected=[p for mark,n,*p in struct.iter_unpack('<BH26H',native) if mark==19 and n==row]
    assert len(selected)==1 and (112,1637) in zip(selected[0][::2],selected[0][1::2])
    assert all((d,0) in zip(selected[0][::2],selected[0][1::2]) for d in (755,778,909,967))
    for path,exe,counter in [(PAIRS/'independent-fixed-point.c','initial','rows'),(PRIOR/'signed-after-equations.c','glue','rows'),(PRIOR/'verify-plane-equations.c','triangles','nr')]:
        c=path.read_text();guard='if('+counter+'!=2)return 2;'
        assert c.count(guard)==1
        # A negative right-hand ID cannot identify a uint16 native record.
        # Accept exactly the single real left-hand record in that mode.
        c=c.replace(guard,'if('+counter+'!=(right<0?1:2))return 2;')
        target=w/(exe+'.c');target.write_text(c);cmd(w,'cc','-std=c11','-O2',target,'-o',w/exe)
    cmd(w,'cc','-std=c11','-O2',PRIOR/'project-native-from-ledger.c','-o',w/'project')
def main():
    assert os.environ['GITHUB_REPOSITORY']=='tharunekam/math-work' and os.environ['GITHUB_REF']=='refs/heads/research/math-fleet/w102'
    request=Path(sys.argv[1]).resolve();row=int(sys.argv[2]);w=Path(sys.argv[3]).resolve()
    assert row in (427,428) and request.parent==HERE/'requests'
    q=json.loads(request.read_text());assert q['scope']==SCOPE and q['original_rows']==[427,428]
    first,last=q['first_stage'],q['last_stage'];assert 1<=first<=last<=64 and last-first<8
    for file,h in q['frozen_blobs'].items():
        assert (REPO/file).resolve().is_relative_to(REPO)
        assert subprocess.check_output(['git','hash-object','--',file],text=True).strip()==h
    b=module('native_bootstrap',PAIRS/'advance-native33-870.py')
    api=module('native_remote',b.RUN/'advance.py')
    common=module('native_glue_helpers',PRIOR/'hosted-closure.py')
    assert api.BRANCH=='research/math-fleet/w102'
    area=HERE.relative_to(REPO)/'results'/f'native19-{row}';w.mkdir(parents=True,exist_ok=True)
    ready=False;prior=None;eq=None
    for stage in range(first,last+1):
        folder=area/f'stage-{stage:03d}';prevfolder=area/f'stage-{stage-1:03d}'
        old=api.remote(folder/'result.json')
        if old is not None:
            saved=json.loads(old);assert saved['scope']==SCOPE and saved['native19']==row and saved['stage']==stage
            if saved['outcome']!='advance':return
            prior=eq=None;continue
        if not ready:prepare(w,row,b);ready=True
        if prior is None:
            if stage==1:
                code,log=cmd(w,w/'initial',row,'-1','prior.bin',allowed=(0,3,4))
                if code:
                    out={'scope':SCOPE,'native19':row,'stage':stage,'outcome':'initial signed contradiction for independent replay','log':log}
                    save(api,area,folder/'result.json',encode(out));return
                prior=(w/'prior.bin').read_bytes();eq=b''
            else:
                raw=api.remote(prevfolder/'result.json');prev=json.loads(raw)
                assert prev['scope']==SCOPE and prev['native19']==row and prev['stage']==stage-1 and prev['outcome']=='advance'
                if stage==first:assert digest(raw)==q['previous_result_sha256'][str(row)]
                prior=restore(api,prevfolder,prev['ledger']);eq=restore(api,prevfolder,prev['next_equations'])
        (w/'prior.bin').write_bytes(prior);(w/'equations.txt').write_bytes(eq)
        record={'scope':SCOPE,'native19':row,'stage':stage,'base':q['scientific_base'],'prior_sha256':digest(prior),'equations_used_sha256':digest(eq)}
        code,log=cmd(w,w/'glue',row,-1,'current.bin','prior.bin','equations.txt',allowed=(0,3,4));record['signed_log']=log
        if code:record['outcome']='signed contradiction for independent replay'
        else:
            cur=(w/'current.bin').read_bytes();assert len(cur)==len(prior)==7612947 and all(x in (0,y) for x,y in zip(prior,cur))
            record['ledger']=packed(api,area,folder,cur);record['inside']=cur.count(1);record['outside']=cur.count(2)
            _,log=cmd(w,w/'triangles',row,-1,'current.bin','observed.txt','all');record['triangle_log']=log
            found=(w/'observed.txt').read_bytes();before=common.records(eq);observed=common.records(found)
            bad=[t for t in observed.values() if int(t.split('|')[1].split()[3])>=0 or int(t.split('|')[1].split()[4])>27]
            added={k:v for k,v in observed.items() if k not in before}
            record['witnesses']=bad;record['discovered_equations']=packed(api,area,folder,found);record['equations_added']=len(added)
            before.update(added);eq=common.serialize(before);record['next_equations']=packed(api,area,folder,eq);prior=cur
            if bad:record['outcome']='translated contradiction for independent replay'
            elif added:record['outcome']='advance'
            else:
                _,log=cmd(w,w/'project','current.bin','forbidden-native-families.txt','all-native-rows.txt')
                counts=[0]*36
                for line in (w/'all-native-rows.txt').read_text().splitlines():
                    mark,_,excluded=map(int,line.split())
                    if excluded<0:counts[mark]+=1
                record['native_projector_log']=log;record['retained_rows_by_native_mark']=counts
                record['forbidden_native_witnesses']=packed(api,area,folder,(w/'forbidden-native-families.txt').read_bytes())
                record['row_witnesses']=packed(api,area,folder,(w/'all-native-rows.txt').read_bytes())
                record['outcome']='empty compulsory native support for independent replay' if 0 in counts else 'bounded signed and translated closure reached a fixed point'
        save(api,area,folder/'result.json',encode(record))
        if record['outcome']!='advance':return

if __name__=='__main__':main()
