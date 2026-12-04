from pathlib import Path
import tempfile,shutil,subprocess,sys,os
here=Path(__file__).resolve().parent
root=here.parents[1];old=root/'w14_constructive'
jobs=['shift_classes','shift_class_local_sieve','shift_prime_powers','rank_one_shift_sieve','surviving_twist_tables','surviving_twist_verify']
with tempfile.TemporaryDirectory() as t:
 p=Path(t)/'w14_constructive';p.mkdir()
 for fn in [j+'.py' for j in jobs]+['weighted_completion_verify.py','weighted_rank4_model.tsv','surviving_twist_sieve.cpp']:shutil.copy(old/fn,p/fn)
 (p.parent/'root').symlink_to(root/'root')
 for i,name in enumerate(jobs):
  if i==5:
   subprocess.run(['g++','-O3','-std=c++17',str(p/'surviving_twist_sieve.cpp'),'-o',str(p/'scan')],check=True)
   z=subprocess.run([p/'scan',p/'source_60.bin'],capture_output=True,check=True)
   assert z.stdout==(old/'source_60.survivors').read_bytes()
   (p/'source_60.survivors').write_bytes(z.stdout)
  z=subprocess.run([sys.executable,p/(name+'.py')]+(['60'] if i>=4 else []),capture_output=True,check=True)
  ref=['source_60.tables','source_60.verify'][i-4] if i>=4 else name+'.log'
  assert z.stdout==(old/ref).read_bytes()
  print('exact stdout',name,ref,flush=True)
 for key in ['shift_candidate_twists.tsv','shift_local_twists.tsv']:assert (p/key).read_bytes()==(old/key).read_bytes()
