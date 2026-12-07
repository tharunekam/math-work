"""Run the physical 21+20 join on an exact range and record counts and witness totals."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('population',type=Path)
parser.add_argument('output',type=Path)
parser.add_argument('bounds',type=int,nargs='+',help='successive pairs of half-open bounds')
args=parser.parse_args()
if len(args.bounds)%2: parser.error('an upper bound is missing')
root=Path(__file__).resolve().parent
out=args.output.resolve()
out.mkdir(exist_ok=True,parents=True)
population=args.population.resolve()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

source=root/'join.cpp'
binary=out/'join'
compile_command=['c++','-std=c++20','-O3','-Wall','-Wextra','-Werror',str(source),'-o',str(binary)]
cc=subprocess.run(compile_command,check=True,capture_output=True,text=True)
assert not cc.stdout and not cc.stderr
manifest=json.loads((population/'manifest.json').read_bytes())
inputs=[]
for chunk in manifest['chunks']:
    path=population/chunk['name']
    if digest(path)!=chunk['sha256']: raise ValueError(path)
    inputs.extend([str(path),str(chunk['prior'])])
keys=['first','end','physical_words','words_passing_separate_reverse_test','forward_pairs',
      'pair_upper_after_separate_tests','forward_pairs_with_reverse_candidate','jointly_compatible_pairs',
      'free_pairs','witness_sum_mod_2pow64']
for low,high in zip(args.bounds[::2],args.bounds[1::2]):
    if not 0<=low<high<=2**22:raise ValueError((low,high))
    command=[str(binary),*inputs,str(low),str(high)]
    start=time.monotonic()
    run=subprocess.run(command,text=True,capture_output=True)
    report=dict(compile=compile_command,command=command,exit_status=run.returncode,stdout=run.stdout,
                stderr=run.stderr,seconds=round(time.monotonic()-start,3),
                sources={f:digest(root/f) for f in ['join.cpp','frontier_search.hpp','census.hpp','run_join.py']},
                manifest_sha256=digest(population/'manifest.json'))
    if not run.returncode:
        numbers,steps=(list(map(int,line.split())) for line in run.stdout.splitlines())
        if len(numbers)!=len(keys) or numbers[:2]!=[low,high] or len(steps)!=29 or sum(steps)!=numbers[7] or numbers[8]:
            raise ValueError(run.stdout)
        report.update(values=dict(zip(keys,numbers)),witness_counts_by_positive_step=steps)
    (out/f'join-{low}-{high}.json').write_text(json.dumps(report,indent=2)+'\n')
    if run.returncode or run.stderr:raise RuntimeError(f'joint search exited {run.returncode}: {run.stderr}')
    print(run.stdout.splitlines()[0],flush=True)
