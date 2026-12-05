"""Re-solve only the antecedent cone of a checked refutation, then lift to the original geometry."""
import argparse
import gzip
import hashlib
import json
import random
import subprocess
import sys
import tempfile
from pathlib import Path

SOURCE = Path('w138-split/packet-search/original.cnf').resolve()
SEED = Path('w138-resumed/verification/w138-e107-solver/results/best.lrat.gz').resolve()
RESULTS = Path('w138-split/recore').resolve()
RUNNER = '/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical'
sys.path.insert(0, str(Path('w138-resumed/research/math-fleet/workers/w93/cert').resolve()))
from replay import replay


def parse_row(line):
    entry = line.split()
    if entry[1] == 'd':
        return None
    numbers = list(map(int, entry))
    zero = numbers.index(0, 1)
    assert numbers[-1] == 0 and all(i>0 for i in numbers[zero+1:-1])
    return numbers[0], numbers[1:zero], numbers[zero+1:-1]


def metrics(trace, total_inputs):
    bases = set()
    refs = 0
    rows = 0
    for line in trace.splitlines():
        _, _, hints = parse_row(line)
        rows += 1
        refs += len(hints)
        bases.update(h for h in hints if h <= total_inputs)
    return sorted(bases), refs, rows


def main():
    args = argparse.ArgumentParser()
    args.add_argument('--parent', default=str(SEED))
    args.add_argument('--seeds', default='1,19,7,43')
    args.add_argument('--budget', type=int, default=16000)
    a = args.parse_args()
    full = SOURCE.read_bytes()
    assert hashlib.sha256(full).hexdigest() == '0beb46f377289c9937c22bbbbdfa1577c63616df58bbc9a07e9d634fe4f1eb6b'
    original = full.decode().splitlines()[1:]
    count = len(original)
    parent_hash = hashlib.sha256(Path(a.parent).read_bytes()).hexdigest()
    trace = gzip.decompress(Path(a.parent).read_bytes()).decode()
    included, prior_refs, prior_steps = metrics(trace, count)
    print('Original input rows, selected core, and previous hints:', count,len(included),prior_refs,flush=True)
    for seed in map(int,a.seeds.split(',')):
        folder = RESULTS / (parent_hash[:10]+'-'+str(seed))
        folder.mkdir(parents=True,exist_ok=True)
        receipt=folder/'receipt.json'
        if receipt.exists():continue
        permutation=included.copy()
        if seed:random.Random(seed).shuffle(permutation)
        with tempfile.TemporaryDirectory(dir=RESULTS) as tmp:
            d=Path(tmp)
            cnf=d/'core.cnf'
            cnf.write_text('p cnf 1040 '+str(len(permutation))+'\n'+'\n'.join(original[j-1] for j in permutation)+'\n')
            command=[RUNNER,'--plain','--stabilizeonly','--no-chrono','--lrat','--no-binary','-q','-n','-c',str(a.budget),str(cnf),str(d/'core.lrat')]
            try:
                trial=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=130)
            except subprocess.TimeoutExpired:
                print('wall limit',seed,flush=True)
                continue
            if trial.returncode != 20:
                print('no refutation at budget',seed,trial.returncode,trial.stdout[-90:],flush=True)
                continue
            def ref(j):
                return permutation[j-1] if j<=len(permutation) else count+j-len(permutation)
            with (d/'core.lrat').open() as src, (d/'lifted.lrat').open('w') as dst:
                for line in src:
                    r=parse_row(line)
                    if r is None:continue
                    i,cl,hints=r
                    print(ref(i),*cl,0,*(ref(h) for h in hints),0,file=dst)
            checked=d/'checked.lrat'
            replay(SOURCE,d/'lifted.lrat',checked)
            out=checked.read_bytes()
            core,nrefs,nrows=metrics(out.decode(),count)
            image=gzip.compress(out,compresslevel=6,mtime=0)
            (folder/'verified.lrat.gz').write_bytes(image)
            report=dict(parent_sha256=parent_hash,seed=seed,parent_constraints=len(included),parent_refs=prior_refs,parent_steps=prior_steps,
                        canonical_input_sha256=hashlib.sha256(full).hexdigest(),core_input_sha256=hashlib.sha256(cnf.read_bytes()).hexdigest(),
                        solver_command=command,solver_exit=trial.returncode,solver_version=subprocess.check_output([RUNNER,'--version'],text=True).strip(),
                        used_inputs=len(core),hints=nrefs,learned_rows=nrows,used_pin_rows=[j for j in core if j>count-7],
                        compressed_sha256=hashlib.sha256(image).hexdigest(),certificate_sha256=hashlib.sha256(out).hexdigest())
            receipt.write_text(json.dumps(report,indent=2)+'\n')
            print('fully verified',seed,nrefs,nrows,len(core),flush=True)


if __name__ == '__main__':
    main()
