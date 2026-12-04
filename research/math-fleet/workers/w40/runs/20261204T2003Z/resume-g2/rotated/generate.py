"""Reorder DPLL decisions using canonical unit propagation and replay every output."""
import argparse
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / 'pruned'
SAT = HERE.parent.parent / 'sat'
DEFAULT_STAGES = '16:6,6:6,32:8,12:8,64:8,16:10,128:6,32:8'


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(*args):
    return subprocess.run(args, check=True, text=True, capture_output=True).stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=HERE)
    parser.add_argument('--cxx', default='g++')
    parser.add_argument('--jobs', type=int, default=2)
    parser.add_argument('--stages', default=DEFAULT_STAGES)
    args=parser.parse_args()
    stages=[tuple(map(int, v.split(':'))) for v in args.stages.split(',')]
    assert all(len(v)==2 and min(v)>0 for v in stages)
    args.output.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory() as temp:
        work=Path(temp)
        header=(SAT/'dpll_probe.cpp').read_text().split('int main(int argc, char **argv) {')[0]
        (work/'watched_solver.hpp').write_text(header)
        # Import the pruner class only, keeping its standalone CLI unchanged.
        (work/'pruner.hpp').write_text((BASE/'prune.cpp').read_text().split('int main(int argc, char **argv) {')[0])
        run(args.cxx,'-O3','-std=c++17','-I',work,HERE/'rotate.cpp','-o',work/'rotate')
        run(args.cxx,'-O3','-std=c++17',SAT/'verify_dpll.cpp','-o',work/'verify')

        def case(n):
            name=f'h{n}-long.tree' if n<4 else 'h4.tree'
            cnf=SAT/'canonical-cases'/f'h{n}.cnf'
            src=BASE/name
            record={'case':n,'input_sha256':digest(src),'cnf_sha256':digest(cnf),'stages':[]}
            for stage,(limit,choices) in enumerate(stages):
                dst=work/f'case-{n}-{stage}.tree'
                stats=json.loads(run(work/'rotate',cnf,src,dst,str(limit),str(choices)))
                assert stats['output_decisions']<=stats['input_decisions']
                verification=json.loads(run(work/'verify',cnf,dst))
                assert verification['branches']==stats['output_decisions'] and verification['independent_replay']=='PASS'
                record['stages'].append({'subtree_limit':limit,'candidate_limit':choices,**stats,'verification':verification,'tree_sha256':digest(dst)})
                print(f'h{n} stage {stage+1} size {stats["output_decisions"]}',flush=True)
                src=dst
                (args.output/name).write_bytes(src.read_bytes())
                (args.output/f'case-{n}.json').write_text(json.dumps(record,indent=2)+'\n')
            return record

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            cases=list(pool.map(case,range(1,5)))
    summary={'generator_sha256':digest(HERE/'generate.py'),'optimizer_sha256':digest(HERE/'rotate.cpp'),
        'base_pruner_sha256':digest(BASE/'prune.cpp'),'solver_sha256':digest(SAT/'dpll_probe.cpp'),
        'verifier_sha256':digest(SAT/'verify_dpll.cpp'),'compiler':run(args.cxx,'--version').splitlines()[0],
        'original_decisions':sum(c['stages'][0]['input_decisions'] for c in cases),
        'final_decisions':sum(c['stages'][-1]['output_decisions'] for c in cases),
        'scope':'All rotations strictly reducing preorder size, with independent occurrence-counting verification after every stage on the original canonical CNF.',
        'receipt_sha256':{f'case-{n}.json':digest(args.output/f'case-{n}.json') for n in range(1,5)}}
    (args.output/'replay.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2),flush=True)


if __name__=='__main__':
    main()
