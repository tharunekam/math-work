"""Rebuild every finite stage of the five-maximum/eleven-light obstruction."""
import hashlib,json,os,shutil,subprocess,sys,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
names=['fourteen-layout.py','reduce-template.py','signed-minor-scan.cpp','make-isotropic.py','search-isotropic.cpp']
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def run(cmd,stdout=None):
    p=subprocess.run(cmd,text=True,capture_output=True,check=True)
    if stdout:Path(stdout).write_text(p.stdout)
    return p.stdout.strip()
with tempfile.TemporaryDirectory(prefix='w102-five-max-') as out:
    os.chdir(out);os.environ['OPENBLAS_NUM_THREADS']='1'
    for f in names:shutil.copyfile(here/f,f)
    r={'inputs':{f:sha(Path(f)) for f in names}}
    r['layouts']=run([sys.executable,names[0]])
    r['cores']=run([sys.executable,names[1]])
    run(['c++','-O3','-std=c++17',names[2],'-o','signs'])
    run(['./signs','five-max-284-sign-input.txt'],'ranks.txt')
    flags=[list(map(int,l.split())) for l in Path('ranks.txt').read_text().splitlines()]
    r['signs']=sum(sum(l[3:]) for l in flags);r['gram_rank_at_most_five']=sum(sum(l[3:9]) for l in flags)
    r['forms']=run([sys.executable,names[3],'6'])
    run(['c++','-O3','-std=c++17',names[4],'-o','isotropic'])
    r['physical']=list(map(int,run(['./isotropic','isotropic-r6.txt','survivors.txt']).split()))
    r['classification_sha256']=sha(Path('five-max-284-reduced.json'))
    r['all_layouts_sha256']=sha(Path('five-max-284-light-arrangements.json'))
    r['sign_histograms_sha256']=sha(Path('ranks.txt'))
    r['isometric_models_sha256']=sha(Path('isotropic-r6.txt'))
    assert len(flags)==220 and r['signs']==433920 and r['gram_rank_at_most_five']==7298
    assert r['physical']==[94,86656,10860,24,0,0] and not Path('survivors.txt').read_bytes()
    print(json.dumps(r,indent=2))
