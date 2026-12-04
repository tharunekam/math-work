"""Fresh table construction, joins and exact rational inversion in an isolated directory."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
root=here.parents[1]
old=root/'w14_constructive'
with tempfile.TemporaryDirectory() as scratch:
    target=Path(scratch)/'w14_constructive'
    target.mkdir()
    for base in ['root','global_after6']:
        (target.parent/base).symlink_to(root/base)
    for name in ['triangle_tables.py','triangle_sieve.cpp','triangle_verify.py','triangle_trace_check.py',
                 'moving_edges.py','moving_edge_tables.py','moving_edge_sieve.cpp','moving_edge_verify.py',
                 'weighted_rank4_model.tsv','weighted_completion_verify.py']:
        shutil.copy(old/name,target/name)
    def run(cmd,ref=None,err=None):
        r=subprocess.run(cmd,cwd=target,capture_output=True,check=True)
        if ref:
            assert r.stdout==(old/ref).read_bytes(),ref
            (target/ref).write_bytes(r.stdout)
            print('matched',ref,flush=True)
        if err:
            assert r.stderr==(old/err).read_bytes(),err
            print('matched',err,flush=True)
    run([sys.executable,'triangle_trace_check.py'],'triangle_trace_check.log')
    for base,tab,sieve,verify,args,standard in [
        ('triangle_8_397','triangle_tables','triangle_sieve','triangle_verify',['8','397'],'c++20'),
        ('moving_2_8_401','moving_edge_tables','moving_edge_sieve','moving_edge_verify',['2','8','401'],'c++17')]:
        run([sys.executable,tab+'.py',*args],base+'.tables')
        run(['c++','-O3','-std='+standard,sieve+'.cpp','-o',sieve])
        run(['./'+sieve,base+'.bin'],base+'.survivors',base+'.search')
        run([sys.executable,verify+'.py',*args],base+'.verify')
        if (here/'independent_join.py').exists():
            r=subprocess.run([sys.executable,here/'independent_join.py',target/base],capture_output=True,check=True)
            print(r.stdout.decode(),end='',flush=True)
