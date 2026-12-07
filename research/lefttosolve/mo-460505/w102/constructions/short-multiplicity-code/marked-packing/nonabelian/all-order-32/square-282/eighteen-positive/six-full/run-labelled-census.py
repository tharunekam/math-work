"""Reproduce all rank-seven labelled signed configurations for six full pair planes."""
from pathlib import Path
import argparse,base64,hashlib,json,lzma,os,shutil,subprocess,sys
SRC=Path(__file__).resolve().parent.parent
def unpack(stem):
    data=lzma.decompress(base64.b64decode((SRC/(stem+'.xz.b64')).read_bytes()));i=0;bag={}
    for e in json.loads((SRC/(stem+'.json')).read_text()):
        b=data[i:i+e['bytes']];i+=len(b)
        assert len(b)==e['bytes'] and hashlib.sha256(b).hexdigest()==e['sha256']
        bag[e['path']]=b
    assert i==len(data)
    return bag
def run(cmd,out=None):
    with (open(out,'wb') if out else open(os.devnull,'wb'))as log:
        subprocess.run(cmd,stdout=log,check=True)
def main():
    p=argparse.ArgumentParser();p.add_argument('work',type=Path);a=p.parse_args()
    a.work.mkdir(parents=True,exist_ok=True);os.chdir(a.work)
    for n in ['eighteen-gram-six.cpp','eighteen-image-small-domain.cpp','signed-edge-conflicts.hpp','eighteen-isotropic-all.py','choose-image-domain.py']:
        shutil.copyfile(SRC/n,n)
    raw=unpack('heavy-results')['signed-subsystems.json']
    Path('signed-subsystems.json').write_bytes(raw)
    models=json.loads(raw);assert len(models)==609
    with open('signs.txt','w')as file:
        for m in models: print(len(m['blocks']),*(a for q in m['blocks']for a in q),file=file)
    run(['c++','-std=c++17','-O3','eighteen-gram-six.cpp','-o','gram'])
    run(['./gram','signs.txt'],'gram.tsv')
    small=[s for s in Path('rank-six-small-gram.tsv').read_bytes().splitlines(keepends=True)if int(s.split()[1])<=4]
    assert len(small)==448;Path('rank-seven-small-gram.tsv').write_bytes(b''.join(small))
    run([sys.executable,'eighteen-isotropic-all.py','7'],'isotropic.log')
    run([sys.executable,'choose-image-domain.py','isotropic-r7.txt','six.txt','6'])
    run(['c++','-std=c++17','-O3','eighteen-image-small-domain.cpp','-o','image'])
    run(['./image','six.txt','images.tsv'],'census.tsv')
    prior=unpack('seven-results')
    assert Path('census.tsv').read_bytes()==prior['rank-seven-six-census.tsv']
    run(['c++','-std=c++17','-O3',str(SRC/'six-full'/'labelled-canonical.cpp'),'-o','canonical'])
    run(['./canonical','images.tsv','classes.tsv'],'classes.log')
    logs=Path('classes.log').read_text();assert logs.startswith('images 2232768 distinct ')
    print(logs,flush=True)
    with open('journals.json','w')as f:
        json.dump({n:hashlib.sha256(Path(n).read_bytes()).hexdigest() for n in ['gram.tsv','census.tsv','classes.tsv','classes.log']},f,sort_keys=True,indent=2)
        f.write('\n')
if __name__=='__main__':main()
