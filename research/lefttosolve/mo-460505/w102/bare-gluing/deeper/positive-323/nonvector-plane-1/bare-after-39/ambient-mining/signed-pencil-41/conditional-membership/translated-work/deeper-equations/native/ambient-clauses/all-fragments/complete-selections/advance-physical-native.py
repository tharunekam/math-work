"""Advance the D41=104 whole-native construction with signed physical incidence constraints."""
import base64,hashlib,importlib.util,json,os,shutil,subprocess,sys,time,zlib
from pathlib import Path
from urllib.error import HTTPError,URLError

HERE=Path(__file__).resolve().parent
SPECTRUM=HERE.parent
NATIVE=SPECTRUM.parent.parent
GEOMETRY=NATIVE.parent
RUN=GEOMETRY.parent
MEM=RUN.parent
BASE=next(p for p in MEM.parents if p.name=='positive-323')
BANK=BASE/'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native'
BARE=BASE/'short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/bare-forest'
REPO=Path.cwd().resolve()
BRANCH='research/math-fleet/w102'
SPEC='specimen-323-D41-104-32-bare-fragments-native'
def digest(data):return hashlib.sha256(data).hexdigest()
def read(p):return json.loads(p.read_text())
def packed(v):return (json.dumps(v,separators=(',',':'))+'\n').encode()
def run(*args,cwd=None):subprocess.run(list(map(str,args)),check=True,cwd=cwd)
def module():
    s=importlib.util.spec_from_file_location('w102_prior',RUN/'advance.py')
    m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def put(api,path,data):
    for i in range(12):
        prev=api.remote(path)
        if prev is not None:
            assert prev==data,'existing worker result has different bytes';return
        try:
            api.api(path,{'branch':BRANCH,'message':'mo-460505: checkpoint D41=104 physical native '+path.name+', 0 sorry','content':base64.b64encode(data).decode()})
        except HTTPError as e:
            if e.code not in (409,422,429,500,502,503,504):raise
        except (TimeoutError,URLError):pass
        prev=api.remote(path)
        if prev is not None:
            assert prev==data,'conflicting appended research state';return
        time.sleep(min(i+1,8))
    raise RuntimeError('native checkpoint write could not be read back')
def prepare(w):
    py=sys.executable
    run(py,MEM/'prepare-membership-ledger.py',REPO,w)
    mask=read(BANK/'absolute-signed-638190.json')
    raw=zlib.decompress(base64.b64decode(mask['bitmask_zlib_base64'],validate=True))
    assert digest(raw)=='2aaa9ad4d98fee222f6250fb2b511d83cf2ce206d494dc3f223b0121503cebd8'
    (w/'forbidden.raw').write_bytes(raw)
    run(py,BANK/'decode-native-59984.py',BANK/'native-59984-physical.json',w/'native.bin')
    for file,exe in [(RUN/'export-conditional-forest.cpp','forest'),(GEOMETRY/'project-glued-planes.cpp','project'),(HERE/'native-physical-effects.cpp','effects')]:
        run('c++','-std=c++17','-O2',file,'-o',w/exe)
    run(w/'forest',104,cwd=w);run(w/'project',104,cwd=w)
    assert digest((w/'projected-plane-104.bin').read_bytes())=='29fe90440aa45e1ac315fdb90f3a050dd6264c540303eef613ebb460f730e016'
    run(w/'effects',0,32,'effects.bin',cwd=w)
    assert digest((w/'effects.bin').read_bytes())=='5810b688bfc13c72f9f36054ca0976041f2378c727602a879e785d452ca0327c'
    old=read(BARE/'canonical-prior-clauses.json');previous=old['older_8453']+old['physical_471']+old['carrier_184']
    previous.extend(r['cells'] for r in read(BARE/'clauses-206.json')['records'])
    assert len(previous)==9314
    (w/'frozen-9314.json').write_bytes(packed(previous))
    shutil.copyfile(BANK/'combined-412-native-projection.json',w/'carrier-28955.json')
    for i in range(0,25011,5000):
        name=f'physical-{i:05d}-{min(i+5000,25011):05d}.json';shutil.copyfile(SPECTRUM/name,w/name)
def main():
    assert os.environ['GITHUB_REPOSITORY']=='tharunekam/math-work' and os.environ['GITHUB_REF']=='refs/heads/'+BRANCH
    request=Path(sys.argv[1]).resolve();w=Path(sys.argv[2]).resolve()
    assert request.parent==HERE/'requests' and request.suffix=='.json'
    cfg=read(request);assert cfg['scope']==SPEC and cfg['node_budget']==256
    end=cfg['through_segment'];assert isinstance(end,int) and 1<=end<=1024
    for path,blob in cfg['git_blobs'].items():
        assert (REPO/path).resolve().is_relative_to(REPO)
        assert subprocess.check_output(['git','hash-object','--',path],text=True).strip()==blob
    out=HERE.relative_to(REPO)/'results'/'D41-104';api=module()
    old=None;learned=[[30746,590506],[246092,2274615]];round_id=1;ready=False
    for seg in range(1,end+1):
        target=out/f'segment-{seg:04d}.json';frozen=api.remote(target)
        if frozen is not None:
            report=json.loads(frozen);assert report['scope']==SPEC and report['segment']==seg and report['round']==round_id
        else:
            if not ready:
                w.mkdir(parents=True,exist_ok=True);prepare(w);ready=True
            learned_path=w/'learned.json';learned_path.write_bytes(packed(learned));dst=w/'selection.json'
            args=[sys.executable,HERE/'choose-physical-native-resumable.py',w,104,dst,'--budget',256,'--effects',w/'effects.bin','--learned',learned_path]
            if old is not None:
                tmp=w/'resume.json';tmp.write_bytes(packed(old));args.extend(['--resume',tmp])
            run(*args);selection=read(dst)
            assert selection['source_native_bank_sha256']=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
            assert selection['physical_effect_tuples']==3736343
            report={'scope':SPEC,'scientific_source':cfg['scientific_source'],'segment':seg,'round':round_id,'selection':selection}
            if selection['status']=='clause-compatible-native-selection':
                assert len(selection['native_rows'])==36
                raw=w/'physical.json'
                run(sys.executable,SPECTRUM.parent/'whole-native-first.py',w,w/'native.bin',dst,NATIVE/'find-compatible-36.py',raw)
                trace=read(raw)
                if trace['status']=='inconsistent-native-selection':
                    compact=w/'reduced.json';run(sys.executable,SPECTRUM/'reduce-physical-joins.py',w,raw,compact);report['conflict']=read(compact)
                else:
                    assert trace['status']=='first-physical-layer-consistent';report['passed_original_anchored_layer']=trace
            put(api,target,packed(report))
        sel=report['selection'];status=sel['status']
        if status=='bounded-open':
            assert sel['continuation'] and sel['search_nodes']==(old['search_nodes'] if old else 0)+256
            old=sel;continue
        if status=='finite-necessary-domain-exhausted' or 'passed_original_anchored_layer' in report:return
        assert status=='clause-compatible-native-selection' and 'conflict' in report
        ids=report['conflict']['canonical_family_ids'];assert ids and ids not in learned
        learned.append(ids);old=None;round_id+=1
if __name__=='__main__':main()
