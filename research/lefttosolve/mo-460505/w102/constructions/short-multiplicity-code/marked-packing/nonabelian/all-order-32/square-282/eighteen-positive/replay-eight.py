"""Recheck the eight-signed-pair rank-six obstruction and 12 explicitly advanced rank-seven cases."""
import argparse,base64,hashlib,json,lzma,os,shutil,subprocess,sys,tempfile
from pathlib import Path
R=Path(__file__).resolve().parent
def run(*args,log=None):
 with open(log or os.devnull,'wb')as out:subprocess.run(args,stdout=out,check=True)
def main():
 p=argparse.ArgumentParser();p.add_argument('signed_inputs',type=Path,help='Directory containing regenerated signed-subsystems.json, unique-signed-hosts.txt, isotropic-r6.txt and isotropic-r7.txt');a=p.parse_args();source=a.signed_inputs.resolve()
 meta=json.loads((R/'eight-results.json').read_text());payload=lzma.decompress(base64.b64decode((R/'eight-results.xz.b64').read_bytes()));at=0
 with tempfile.TemporaryDirectory()as work:
  os.chdir(work)
  for f in ['signed-subsystems.json','unique-signed-hosts.txt','isotropic-r6.txt','isotropic-r7.txt']:shutil.copyfile(source/f,f)
  for f in ['signed-edge-conflicts.hpp','choose-image-domain.py','projective-labelled-images.py','verify-eight-radials.py']:shutil.copyfile(R/f,f)
  for name in ['eighteen-image-small-domain','project-eight-full','inside-eight-full','first-pair-completions','pair-sections-pivot']:
   run('c++','-std=c++17','-O3',str(R/(name+'.cpp')),'-o',name)
  run(sys.executable,'choose-image-domain.py','isotropic-r6.txt','r6','8')
  run(sys.executable,'choose-image-domain.py','isotropic-r7.txt','r7','8','9','10','triple')
  run('./eighteen-image-small-domain','r6','rank-six-eight-all.tsv',log='rank-six-eight-census.tsv')
  run('./eighteen-image-small-domain','r7','rank-seven-high-all.tsv')
  run('./project-eight-full','unique-signed-hosts.txt','rank-seven-high-all.tsv','projected',log='project-eight-full.log')
  assert not Path('projected').read_bytes()
  run('./inside-eight-full','unique-signed-hosts.txt','rank-six-eight-all.tsv','local-pivots',log='inside-eight-base.log');assert not Path('local-pivots').read_bytes()
  run(sys.executable,'verify-eight-radials.py',log='verify-eight-radials.log')
  for j,f in [(6,'rank-six-eight-all.tsv'),(7,'rank-seven-high-all.tsv')]:
   run(sys.executable,'projective-labelled-images.py',f,f'eight-projective-r{j}.json',f'eight-physical-r{j}.tsv')
  run('./first-pair-completions','unique-signed-hosts.txt','eight-physical-r7.tsv','twelve-pair-sections.tsv',log='twelve-pair-sections.log')
  run('./pair-sections-pivot','unique-signed-hosts.txt','twelve-pair-sections.tsv','twelve-pivot-domains.tsv',log='twelve-pivot-domain.log')
  for e in meta:
   b=Path(e['path']).read_bytes();assert len(b)==e['bytes']and hashlib.sha256(b).hexdigest()==e['sha256']and b==payload[at:at+len(b)],e['path'];at+=len(b)
  assert at==len(payload);print('PASS 52,464 contractions, 40 rank-six images, zero viable rank-six pivots; 12 explicit rank-seven pair-plane extensions.')
if __name__=='__main__':main()
