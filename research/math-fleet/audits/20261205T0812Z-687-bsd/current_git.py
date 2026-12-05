"""Authenticate the already captured recent PR roster by directly reading immutable Git trees."""
import collections
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
from zipfile import ZipFile

TARGETS = ('Erdos687.erdos_687.parts.i','wp-birch-and-swinnerton-dyer-conjecture','WeierstrassCurve.Affine.NumberField.strongBSD')
PIN = {15917524506:'247e906dfde8254e9606978521664e680d0c675c683c832b7b6dccb90a10dd91',15924801655:'402b663bfcf3965fa4a2af79d8aa72b62324685d6cdee06f1bf6c00471ed9aa5'}
OUT=Path('delta-evidence')
OUT.mkdir(exist_ok=True)
GIT=['git','-c','pack.threads=1','-c','core.deltaBaseCacheLimit=32m']
ENV={**os.environ,'GIT_NO_LAZY_FETCH':'1'}
UP='lefttosolve2/open-math-agents'


def shell(args,cin=None,repo=None,check=True):
    return subprocess.run(args,input=cin,cwd=repo,env=ENV,capture_output=True,timeout=250,check=check)


def archive(ident):
    endpoint=f'repos/tharunekam/math-work/actions/artifacts/{ident}/zip'
    raw=shell(['gh','api',endpoint]).stdout
    if hashlib.sha256(raw).hexdigest()!=PIN[ident]:raise ValueError('Artifact hash changed')
    return ZipFile(io.BytesIO(raw))


def hits(path):
    return any(path.startswith(t+'.') and path.endswith('.lean') for t in TARGETS)


def native(chunks,source,known,allhits):
    if not chunks:return set()
    with tempfile.TemporaryDirectory()as work:
        shell(GIT+['init','-q','--bare',work])
        shell(GIT+['remote','add','origin','https://github.com/'+source+'.git'],repo=work)
        shell(GIT+['config','remote.origin.promisor','true'],repo=work)
        shell(GIT+['config','remote.origin.partialclonefilter','blob:none'],repo=work)
        group=sorted(chunks)
        query=('\n'.join(group)+'\n').encode()
        fetched=shell(GIT+['-c','protocol.version=2','-c','fetch.negotiationAlgorithm=noop','fetch','-q','--depth=1','--no-tags','--no-auto-maintenance','--no-write-fetch-head','--recurse-submodules=no','--filter=blob:none','--stdin','origin'],query,work,False)
        rows=shell(GIT+['cat-file','--batch-check=%(objectname) %(objecttype)'],query,work).stdout.decode().splitlines()
        found=set()
        requested={}
        for sha,line in zip(group,rows,strict=True):
            if line!=sha+' commit':continue
            root=shell(GIT+['rev-parse',sha+'^{tree}'],repo=work).stdout.decode().strip()
            files=shell(GIT+['ls-tree',root,'--','proofs','reductions'],repo=work).stdout.decode().splitlines()
            known[sha]={'root':root,'source':source,'dirs':{}}
            for entry in files:
                header,kind=entry.split('\t',1);mode,typ,oid=header.split()
                known[sha]['dirs'][kind]=[mode,typ,oid]
                if typ=='tree':requested.setdefault(oid,[]).append([sha,kind])
            found.add(sha)
        with subprocess.Popen(GIT+['cat-file','--batch'],cwd=work,env=ENV,stdin=subprocess.PIPE,stdout=subprocess.PIPE)as reader:
            for oid,users in requested.items():
                reader.stdin.write((oid+'\n').encode());reader.stdin.flush()
                hdr=reader.stdout.readline().split()
                if len(hdr)!=3 or hdr[0].decode()!=oid or hdr[1]!=b'tree':raise ValueError(('unavailable directory',oid,hdr))
                size=hdr[2];raw=reader.stdout.read(int(size))
                if reader.stdout.read(1)!=b'\n' or hashlib.sha1(b'tree '+size+b'\0'+raw).hexdigest()!=oid:raise ValueError(('corrupt directory',oid))
                if any(b' '+t.encode()+b'.' in raw for t in TARGETS):
                    pos=0
                    while pos<len(raw):
                        sep=raw.index(b' ',pos);end=raw.index(b'\0',sep+1);name=raw[sep+1:end].decode(errors='replace')
                        if hits(name):allhits.append({'tree':oid,'name':name,'mode':raw[pos:sep].decode(),'object':raw[end+1:end+21].hex(),'users':users})
                        pos=end+21
            reader.stdin.close()
        remaining=set(group)-found
        if remaining:print('native unavailable',source,len(remaining),'of',len(group),'fetch status',fetched.returncode,flush=True)
    if len(remaining)>1:
        parts=sorted(remaining);m=len(parts)//2
        return native(parts[:m],source,known,allhits)|native(parts[m:],source,known,allhits)
    return remaining


def gh(path):
    for attempt in range(3):
        r=shell(['gh','api','repos/'+UP+'/'+path],check=False)
        if not r.returncode:return json.loads(r.stdout)
        if attempt==2:raise RuntimeError(r.stderr.decode(errors='replace')[-400:])
        time.sleep(2**attempt)


def changed(pr,sha):
    def ident():
        d=gh('pulls/'+str(pr));return[d['base']['sha'],d['head']['sha'],d['changed_files']]
    a=ident()
    if a[1]!=sha:return {'gap':'head changed from roster','current':a}
    files={}
    for page in range(1,(a[2]+99)//100+1):
        for row in gh(f'pulls/{pr}/files?per_page=100&page={page}'):
            files[row['filename']]=[row['status'],row['sha'],row.get('previous_filename')]
    if len(files)!=a[2] or a!=ident():return {'gap':'incomplete or changed','current':a,'count':len(files)}
    hs=[(k,v)for k,v in files.items() if any(s and '/' in s and s.split('/',1)[0] in ('proofs','reductions','statements') and hits(s.split('/',1)[1]) for s in (k,v[2]))]
    return {'current':a,'files':files,'hits':hs}


def main():
    with archive(15917524506) as old,old.open('git-observations.jsonl')as h:
        historical={(n,sha) for s,n,sha,*_ in map(json.loads,h) if isinstance(n,int) and s.startswith('lefttosolve2/')}
    with archive(15924801655)as roster:
        raw=roster.read('roster.jsonl')
    data={r['number']:r for r in map(json.loads,raw.splitlines())}
    delta={v['number']:v['headRefOid']for v in data.values() if (v['number'],v['headRefOid'])not in historical}
    if (len(data),len(delta))!=(3521,684):raise ValueError(('roster mismatch',len(data),len(delta)))
    own=int(os.environ['SHARD'])
    wanted={n:sha for n,sha in delta.items() if n%4==own}
    grouped=sorted(set(wanted.values()))
    native_records={};allhits=[];rest_records={};gaps=[]
    for index in range(0,len(grouped),56):
        group=grouped[index:index+56]
        missing=native(group,UP,native_records,allhits)
        for sha in missing:
            for n,s in wanted.items():
                if sha!=s:continue
                try:
                    rec=changed(n,sha);rest_records[n]=rec
                    if 'gap'in rec:gaps.append([n,sha,rec['gap']])
                    elif rec['hits']:allhits.append({'pr':n,'rest_hits':rec['hits']})
                except Exception as ex:gaps.append([n,sha,str(ex)])
        print('group',index+len(group),'/',len(grouped),'hits',allhits,'gaps',len(gaps),flush=True)
        (OUT/'native.json').write_text(json.dumps(native_records,separators=(',',':')))
        (OUT/'fallback.json').write_text(json.dumps(rest_records,separators=(',',':')))
    result={'inputs':PIN,'shard':own,'targets':TARGETS,'all_roster':len(data),'all_delta':len(delta),'target_versions':wanted,'native_commits':len(native_records),'fallbacks':len(rest_records),'hits':allhits,'gaps':gaps}
    (OUT/'summary.json').write_text(json.dumps(result,indent=2)+'\n')
    print('TARGET RESULTS',allhits,'GAPS',gaps,flush=True)
    return int(bool(gaps))


if __name__=='__main__':
    raise SystemExit(main())
