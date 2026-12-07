"""Cold rebuild of the signed five-maximum host census and rank-seven high-host slices."""
import hashlib,json,os,shutil,subprocess,sys,tempfile
from pathlib import Path
R=Path(__file__).resolve().parent
def run(*cmd,output=None):
 with (open(output,'wb')if output else open(os.devnull,'wb'))as out:subprocess.run(cmd,stdout=out,check=True)
def main():
 with tempfile.TemporaryDirectory()as work:
  os.chdir(work)
  for f in ['signed-host-layouts.py','canonical-signed-hosts.py','eighteen-gram-six.cpp','eighteen-isotropic-all.py','choose-image-domain.py','eighteen-image-census.cpp','signed-edge-conflicts.hpp']:
   shutil.copyfile(R/f,f)
  run(sys.executable,'signed-host-layouts.py',output='signed-host-layouts.log');run(sys.executable,'canonical-signed-hosts.py',output='canonical-signed-hosts.log')
  run('c++','-std=c++17','-O3','eighteen-gram-six.cpp','-o','gram');run('./gram','unique-signed-hosts.txt',output='gram-histograms.tsv')
  C=Path('rank-six-small-gram.tsv').read_bytes().splitlines(keepends=True);assert len(C)==17344
  smaller=[r for r in C if int(r.split()[1])<=4];assert len(smaller)==448;Path('rank-seven-small-gram.tsv').write_bytes(b''.join(smaller))
  run(sys.executable,'eighteen-isotropic-all.py','7',output='rank-seven-systems.log')
  run(sys.executable,'choose-image-domain.py','isotropic-r7.txt','rank-seven-high.txt','8','9','10','triple')
  run(sys.executable,'choose-image-domain.py','isotropic-r7.txt','rank-seven-seven.txt','7')
  run('c++','-std=c++17','-O3','eighteen-image-census.cpp','-o','images')
  for label in ['high','seven']:
   run('./images',f'rank-seven-{label}.txt',f'reps-{label}',output=f'rank-seven-{label}-census.tsv')
  run(sys.executable,'eighteen-isotropic-all.py','6',output='rank-six-systems.log')
  run(sys.executable,'choose-image-domain.py','isotropic-r6.txt','rank-six-high.txt','9','10','triple')
  run('./images','rank-six-high.txt','rank-six-reps',output='rank-six-high-census.tsv')
  ref=json.loads((R/'initial-census-sha256.json').read_text())
  for name,sha in ref.items():
   assert hashlib.sha256(Path(name).read_bytes()).hexdigest()==sha,name
  print('PASS 743 incidence layouts, 609 signed subsystems, 1,073,308 sign settings, 448 small-Gram systems for rank seven, 48 high-host images and 7,728 seven-full images.')
if __name__=='__main__':main()
