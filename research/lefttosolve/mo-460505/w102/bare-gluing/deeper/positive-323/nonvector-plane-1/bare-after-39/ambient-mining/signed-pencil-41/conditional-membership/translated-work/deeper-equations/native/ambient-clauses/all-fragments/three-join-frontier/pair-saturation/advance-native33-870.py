"""Check the 42 disjoint native-19 partners reserved for hosted saturation of native 33#870."""
import base64,hashlib,importlib.util,json,os,struct,subprocess,sys,time,zlib
from urllib.error import HTTPError,URLError
from pathlib import Path
HERE=Path(__file__).resolve().parent
SPECTRUM=HERE.parent.parent
NATIVE=SPECTRUM.parent.parent
RUN=NATIVE.parent.parent
MEM=RUN.parent
BASE=next(p for p in MEM.parents if p.name=='positive-323')
BANK=BASE/'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native'
REPO=Path.cwd().resolve()
SCOPE='specimen323-native33-870-final42'
def read(p):return json.loads(p.read_text())
def dump(q):return (json.dumps(q,separators=(',',':'))+'\n').encode()
def sha(x):return hashlib.sha256(x).hexdigest()
def run(*args,cwd=None):subprocess.run(list(map(str,args)),cwd=cwd,check=True)
def imported(name,path):
    s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def prepare(w):
    run(sys.executable,MEM/'prepare-membership-ledger.py',REPO,w)
    run(sys.executable,BANK/'decode-native-59984.py',BANK/'native-59984-physical.json',w/'native.bin')
    raw=zlib.decompress(base64.b64decode(read(HERE.parent/'all-three-pairs-audit.json')['residual_zlib_base64'],validate=True))
    assert sha(raw)=='b80f5c3669aaaad4b54dd9332211eb2a9cb9b13ce482c45856f06f75f1b9aeb7'
    (w/'three-pairs-residual.bin').write_bytes(raw)
    L=[];R=[]
    for mark,n,*_ in struct.iter_unpack('<BH'+'HH'*13,(w/'native.bin').read_bytes()):
        if mark in (19,33):(L if mark==19 else R).append(n)
    assert len(L)==515 and len(R)==1648 and R[297]==870
    eligible=[r for i,r in enumerate(L) if raw[206*i+297//8]>>(297%8)&1]
    assert eligible==read(HERE/'first-two-conditional-exclusions.json')['eligible_support19_rows'] and len(eligible)==62
    run('c++','-std=c++17','-O2',HERE/'native-pair-translates.cpp','-o',w/'pair')
    return eligible
def publish(api,target,content,row):
    permitted=HERE.relative_to(REPO)/'results'/'native33-870'/f'native19-{row:04d}.json'
    assert target==permitted
    for i in range(12):
        current=api.remote(target)
        if current is not None:
            assert current==content;return
        try:
            api.api(target,{'branch':api.BRANCH,'message':f'mo-460505: check native 19#{row} with 33#870 through conditional plane closure, 0 sorry','content':base64.b64encode(content).decode()})
        except HTTPError as e:
            if e.code not in (409,422,429,500,502,503,504):raise
        except (TimeoutError,URLError):pass
        current=api.remote(target)
        if current is not None:
            assert current==content;return
        time.sleep(min(8,i+1))
    raise RuntimeError('could not verify the per-pair research checkpoint')
def main():
    assert os.environ['GITHUB_REPOSITORY']=='tharunekam/math-work' and os.environ['GITHUB_REF']=='refs/heads/research/math-fleet/w102'
    path=Path(sys.argv[1]).resolve();lane=int(sys.argv[2]);w=Path(sys.argv[3]).resolve()
    assert path.parent==HERE/'requests' and 0<=lane<3
    q=read(path);assert q['scope']==SCOPE and q['native33_original']==870
    all_ids=read(HERE/'first-two-conditional-exclusions.json')['eligible_support19_rows']
    assert len(all_ids)==62 and q['local_prefix']==all_ids[:20] and q['hosted_suffix']==all_ids[20:]
    for filepath,blob in q['git_blobs'].items():
        assert (REPO/filepath).resolve().is_relative_to(REPO)
        assert subprocess.check_output(['git','hash-object','--',filepath],text=True).strip()==blob
    api=imported('w102_pair_api',RUN/'advance.py')
    ready=False
    for row in all_ids[20:][lane::3]:
        target=HERE.relative_to(REPO)/'results'/'native33-870'/f'native19-{row:04d}.json'
        existing=api.remote(target)
        if existing is not None:
            saved=json.loads(existing)
            assert saved['scope']==SCOPE and saved['native_rows']==[[19,row],[33,870]] and saved['scientific_source']==q['scientific_source']
            continue
        if not ready:
            w.mkdir(parents=True,exist_ok=True);assert prepare(w)==all_ids;ready=True
        (w/'one.txt').write_text(f'{row} 870\n')
        run(w/'pair','one.txt','translated',HERE/'pair-translated-planes.py',MEM/'translate-pencil-planes.py',cwd=w)
        output=w/f'translated-{row}-870.txt';head=output.read_text().splitlines()[0].split();status=head[0]
        assert [int(k) for k in head[1:3]]==[row,870]
        record={'scope':SCOPE,'scientific_source':q['scientific_source'],'native_rows':[[19,row],[33,870]],'verdict':status,'waves':int(head[3]),'positive_anchors_processed':int(head[4]),'signed_tests':int(head[5]),'independent_union_count':int(head[6])}
        if status=='translated-open':
            geometry=read(output.with_suffix('.geometry.json'));assert 'witness' not in geometry and geometry['native_rows']==record['native_rows']
            record['open_fixed_point']=geometry
        else:
            assert status in ('opposite','capacity','translated-conflict')
            verified=w/'pulse.json';run(sys.executable,HERE/'audit-native-translates.py',w,verified)
            matches=[x for x in read(verified)['verified_exclusions'] if x['native_rows']==record['native_rows']]
            assert len(matches)==1 and matches[0]['reason']==status
            record['independent_physical_certificate']=matches[0]
        publish(api,target,dump(record),row)
if __name__=='__main__':main()
