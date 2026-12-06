#!/usr/bin/env python3
"""Audit original GitHub Actions ZIPs without changing source or running Lean."""
import collections, hashlib, io, json, pathlib, sys, zipfile

ARTIFACTS = [
    (47559210189,15960786235,'w842-original-77.zip',68127,'799be82d96041908b9df454cb8913b8af448f5da9e13291d078a43baf2f6a548'),
    (47561370172,15962075955,'w842-original-432-15962075955.zip',212645,'d7cf56a231fef0acfcf20d66bf72eed9b293cfa98b22577f8b1701f497a04e67'),
    (47567191297,15964167184,'w842-original-21.zip',52615,'c3c73ab3df3bd7b86a38ac8503671e7a8f44982a98f3ecd6ac660d75ef9174dd'),
    (47566326921,15963794459,'w842-original-upper.zip',169577,'d3927bdf4cb1f373c17d2311ce4fde741c03bb06a1a4aac07ece4a684fbf99a1'),
    (47585475137,15965276570,'w103-prime-power-original.zip',368057,'022acfc9d1e342f9c31d3e8f33633996eb3e0d5d916b7bedf871a60c15ba79dd'),
    (47588185415,15965559142,'w405-original-accepted-47588185415.zip',12081,'9ad5a82b4a89a46356721a52941a8f86732f8e04bd364a57ec195b75d3d13369'),
]

def sha(d): return hashlib.sha256(d).hexdigest()
def blob(d): return hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()
def load(z,n): return json.loads(z.read(n))
def check_manifest(z):
    assert z.testzip() is None
    listed=set()
    for line in z.read('SHA256SUMS').decode().splitlines():
        h,name=line.split(None,1); name=name.strip().removeprefix('./')
        assert name not in listed and sha(z.read(name))==h
        listed.add(name)
    assert listed=={i.filename for i in z.infolist() if not i.is_dir()}-{'SHA256SUMS'}
    return len(listed)

def binding(data,expected):
    assert sha(data)==expected['sha256'] and blob(data)==expected.get('blob',expected.get('git_blob'))
    if 'bytes' in expected: assert len(data)==expected['bytes']

def verdict(z,name):
    raw=z.read(name); v=json.loads(raw)
    return {'name':name,'target':v['target'],'verdict':v['verdict'],'reason':v['reason'],'bytes':len(raw),'sha256':sha(raw),'blob':blob(raw),'log_sha256':sha(v['log'].encode()),'errors_in_log':[l for l in v['log'].splitlines() if ': error:' in l]}

def main():
    root=pathlib.Path(sys.argv[1] if len(sys.argv)>1 else '.')
    reports=[]
    for run,artifact,name,size,digest in ARTIFACTS:
        data=(root/name).read_bytes();assert len(data)==size and sha(data)==digest
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            r={'run':run,'artifact':artifact,'file':name,'bytes':size,'sha256':digest,'members':len(z.infolist()),'manifest_entries':check_manifest(z)}
            if 'module-results.json' in z.namelist():
                a=load(z,'input.json');mods=load(z,'module-results.json')
                assert set(mods)=={x['name'] for x in a['modules']}
                for m in a['modules']: binding(z.read('sources/'+m['name']+'.lean'),m)
                assert sha(z.read('sources/Audit.lean'))==a['audit_sha256']
                r.update(worker=a['worker'],canonical=a['canonical'],source_bindings=len(a['modules']),audit_source_sha256=a['audit_sha256'],counts=dict(collections.Counter(v['status'] for v in mods.values())),failed=sorted(k for k,v in mods.items() if v['status']=='failed'),blocked=sorted(k for k,v in mods.items() if v['status']=='blocked'),diagnostics=[])
                for k in r['failed']:
                    raw=z.read('modules/'+k+'.jsonl')
                    ds=[json.loads(l) for l in raw.splitlines() if l]
                    r['diagnostics'].append({'module':k,'raw_sha256':sha(raw),'errors':[{ 'line':d['pos']['line'],'column':d['pos']['column'],'first_line':d['data'].splitlines()[0],'data_sha256':sha(d['data'].encode())} for d in ds if d.get('severity')=='error']})
            elif name=='w842-original-upper.zip':
                a=load(z,'inputs.json')
                for k,v in a['files'].items():binding(z.read('sources/'+k),v)
                r.update(worker=a['worker'],canonical=a['canonical'],source_bindings=a['files'],verdicts=[verdict(z,k+'-verdict.json') for k in ['parent','adjacent','uniform']])
            elif name=='w103-prime-power-original.zip':
                a=load(z,'verification.json')
                for k,v in a['sources'].items():binding(z.read('sources/'+k.replace('.','/')+'.lean'),v)
                assert all(v['exit']==0 for v in a['steps'].values()) and a['verification']=='accepted'
                nested=z.read('original.zip');assert sha(nested)==a['original_archive_sha256']
                with zipfile.ZipFile(io.BytesIO(nested)) as nz: original_count=check_manifest(nz)
                r.update(worker=a['source_commit'],source_bindings=len(a['sources']),steps_zero_exit=len(a['steps']),verification=a['verification'],axioms=a['theorems'],nested_original_sha256=sha(nested),nested_manifest_entries=original_count)
            else:
                a=load(z,'inputs.json');d=z.read('sources/Solution.lean');assert sha(d)==a['request']['sources']['Solution'];v=verdict(z,'verdict.json');assert v['verdict']=='accepted' and z.read('checker.exit').strip()==b'0'
                r.update(worker=a['worker'],canonical=a['canonical'],source={'bytes':len(d),'sha256':sha(d),'blob':blob(d)},verdict=v)
            reports.append(r)
    print(json.dumps(reports,sort_keys=True,separators=(',',':')))

if __name__=='__main__':main()
