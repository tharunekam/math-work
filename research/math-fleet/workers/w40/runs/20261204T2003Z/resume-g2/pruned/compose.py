"""Compose the archived split tree with its 150 leaf proofs and independently replay the result."""
import argparse
import json
import subprocess
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SAT = HERE.parent.parent / 'sat'


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def run(*args):
    r = subprocess.run(args, capture_output=True, text=True, check=True)
    return r.stdout


def walk(node, manifest, core_inputs, srcdir, solver, temp, used, outer, leaf_hashes):
    if node['id'] in used:
        raise ValueError(f'duplicate manifest node {node["id"]}')
    used.add(node['id'])
    if node['status'] == 'solved':
        key = node['id']
        core = core_inputs / (key + '-core.cnf')
        path = (srcdir if srcdir else temp) / (key + '.tree')
        if srcdir is None:
            result = json.loads(run(solver, core, path, '3600', '2000000000'))
            if result['result'] != 'UNSAT_UNVERIFIED':
                raise ValueError(f'no unsatisfiable tree for {key}')
        leaf_hashes[key] = [digest(core), digest(path)]
        return list(map(int, path.read_text().split()))
    if node['status'] != 'split':
        raise ValueError(f'incomplete node {node["id"]}')
    left, right = [manifest[x] for x in node['children']]
    v = left['units'][-1]
    assert left['parent'] == right['parent'] == node['id']
    assert abs(v) == node['split_variable']
    assert left['units'] == node['units'] + [v] and right['units'] == node['units'] + [-v]
    outer.append(v)
    return [v] + walk(left,manifest,core_inputs,srcdir,solver,temp,used,outer,leaf_hashes) + walk(
        right,manifest,core_inputs,srcdir,solver,temp,used,outer,leaf_hashes)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--split',required=True,type=Path,help='Extracted sat/split-tree from sat-certified-tree.tar.xz')
    p.add_argument('--inner',type=Path,help='Optional directory of pregenerated nNNNNN.tree files')
    p.add_argument('--output',default=HERE,type=Path)
    p.add_argument('--cxx',default='g++')
    a=p.parse_args()
    a.output.mkdir(parents=True,exist_ok=True)
    data=json.loads((a.split/'TREE.json').read_bytes())
    assert data['complete'] and len(data['roots'])==4
    used,outer,leaf_hashes,receipts=set(),[],{},[]
    names=['h1-long.tree','h2-long.tree','h3-long.tree','h4.tree']
    with TemporaryDirectory() as t:
        tmp=Path(t)
        (tmp/'watched_solver.hpp').write_text((SAT/'dpll_probe.cpp').read_text().split('int main(int argc, char **argv) {')[0])
        for name,source in [('prune',HERE/'prune.cpp'),('verify',SAT/'verify_dpll.cpp'),('solver',SAT/'dpll_probe.cpp')]:
            run(a.cxx,'-std=c++17','-O3','-I',tmp,source,'-o',tmp/name)
        for n,key in enumerate(data['roots'],1):
            root=data['nodes'][key]
            cnf=SAT/'canonical-cases'/f'h{n}.cnf'
            assert root['cnf_sha256']==digest(cnf) and root['canonical_case']==n
            tree=walk(root,data['nodes'],a.split,a.inner,tmp/'solver',tmp,used,outer,leaf_hashes)
            raw=tmp/f'raw-{n}.tree';raw.write_text(' '.join(map(str,tree))+'\n')
            dst=a.output/names[n-1]
            stats=json.loads(run(tmp/'prune',cnf,raw,dst))
            verification=json.loads(run(tmp/'verify',cnf,dst))
            assert verification['independent_replay']=='PASS' and stats['output_decisions']==verification['branches']
            receipts.append({'case':n,'cnf_sha256':digest(cnf),'raw_tree_sha256':digest(raw),
                'pruned_tree_sha256':digest(dst),'pruning':stats,'verification':verification})
            print(json.dumps(receipts[-1]),flush=True)
    assert used==set(data['nodes']) and len(leaf_hashes)==150 and len(outer)==146
    receipt={'generator_sha256':digest(HERE/'compose.py'),'pruner_sha256':digest(HERE/'prune.cpp'),
        'solver_sha256':digest(SAT/'dpll_probe.cpp'),'verifier_sha256':digest(SAT/'verify_dpll.cpp'),
        'manifest_sha256':digest(a.split/'TREE.json'),'compiler':run(a.cxx,'--version').splitlines()[0],
        'leaf_tree_count':len(leaf_hashes),'outer_split_count':len(outer),
        'leaf_input_digest':sha256(json.dumps(leaf_hashes,sort_keys=True).encode()).hexdigest(),
        'leaf_input_format':'SHA-256 of sorted JSON mapping each leaf ID to [core SHA-256, tree SHA-256].',
        'cases':receipts,'scope':'Complete independent occurrence-counting DPLL replay on all four canonical input CNFs; Lean model transport and kernel replay are separate.'}
    (a.output/'canonical-replay.json').write_text(json.dumps(receipt,indent=2)+'\n')


if __name__=='__main__':
    main()
