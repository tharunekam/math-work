"""Run the inherited variable-pivot sieve on the saturated fiber-0 model."""
from pathlib import Path
import sys, tempfile, subprocess, shutil
here=Path(__file__).resolve().parent
shared=here.parent/'w14_constructive'
sys.path.insert(0,str(shared))
rad,depth=map(int,sys.argv[1:3])
def program(name,folder,args):
 old=sys.argv[:]
 sys.argv=[name,*map(str,args)]
 try:exec(compile((shared/name).read_text(),name,'exec'),{'__file__':str(folder/name),'__name__':'__main__'})
 finally:sys.argv=old
with tempfile.TemporaryDirectory() as t:
 folder=Path(t);(folder/'weighted_rank4_model.tsv').symlink_to(here/'weighted_model.tsv')
 exe=folder/'pivot_search'
 subprocess.run(['g++','-O3','-std=c++17',str(shared/'variable_pivot_search.cpp'),'-o',str(exe)],check=True)
 for i in (0,1):
  program('variable_pivot_tables.py',folder,[rad,depth,i]);prefix=folder/f'variable_{i}_{rad}_{depth}'
  with prefix.with_suffix('.survivors').open('w') as out:subprocess.run([str(exe),str(prefix)+'.bin',str(prefix)+'.pairs'],stdout=out,check=True)
  for suffix in ('.pairs','.survivors'):shutil.copyfile(str(prefix)+suffix,here/(prefix.name+suffix))
  program('variable_pivot_verify.py',folder,[i,rad,depth])
  if (folder/'verified_witness.json').exists():shutil.copyfile(folder/'verified_witness.json',here/'verified_witness.json')
