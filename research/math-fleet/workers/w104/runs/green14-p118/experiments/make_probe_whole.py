"""Turn a complete minimized failed-literal tree into an independently recheckable Lean proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

experiments = Path(__file__).resolve().parent
packet = experiments.parent
sys.path.insert(0, str(packet / 'upstream'))
from packed import N, pack, propagate
from make_probe_branch import literal_list

lean_namespace = 'Green14Packed.Sweep.Iteration.ProbeWhole1146'
prefix = 'ProbeWhole1146'


def start(imports):
    return ['import ' + dep for dep in imports] + [
        'namespace ' + lean_namespace,
        'set_option maxHeartbeats 0',
        'set_option maxRecDepth 30000',
    ]


def plane(pins, forced):
    width = max(1, len(forced))
    full = (1 << width) - 1
    red = [0] * N
    blue = [0] * N
    for point, value in pins:
        (red if value else blue)[point] = full
    for lane, (point, forced_value) in enumerate(forced):
        (blue if forced_value else red)[point] |= 1 << lane
    return width, pack(red, width), pack(blue, width)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def generate(trace, target):
    data = json.loads(trace.read_bytes())
    nodes = data['nodes']
    modules = {}
    imports = {}
    definitions = start(['FailedLiterals'])
    data_name = prefix + 'Data'
    root = data['root']

    def save(module, lines, dependencies):
        source = target / (module + '.lean')
        source.write_text('\n'.join(lines + ['end ' + lean_namespace]) + '\n')
        modules[module] = digest(source)
        imports[module] = dependencies

    def visit(i, pins, lhs):
        node = nodes[str(i)]
        current = f'base{i}_0'
        definitions.append(f'def {current} : List (Fin 218 × Bool) := ' + lhs)
        dependencies = [data_name]
        branches = []
        if node['point'] is not None:
            for index, color in [(node['yes'], True), (node['no'], False)]:
                dependencies.append(prefix + 'N' + str(index))
                branches.append((index, color))
        out = start(dependencies)
        layers = list(zip(node['normal'], node['fuels'], strict=True))
        contradiction = node.get('contradiction')
        if contradiction is not None:
            layers.append(([(contradiction, True), (contradiction, False)], node['leaf_fuel']))
        proof = []
        for stage, (forced, fuel) in enumerate(layers):
            w, red, blue = plane(pins, forced)
            live, _, _, actual = propagate(w, red, blue)
            assert actual == fuel and not live
            name = f'probes{i}_{stage}'
            nxt = f'base{i}_{stage+1}'
            definitions.extend([
                f'def {name} : List (Fin 218 × Bool) := ' + literal_list(forced),
                f'def {nxt} := {name} ++ {current}',
            ])
            proof.append(f'theorem close{i}_{stage} : SolvedPins {current} := ' +
                         f'closeAfterProbes {w} {fuel} {current} {name} {hex(red)} {hex(blue)} ' +
                         f'(by decide +kernel) (by decide +kernel) close{i}_{stage+1}')
            pins = list(forced) + pins
            current = nxt
        conclusion = f'theorem close{i}_{len(layers)} : SolvedPins {current} := '
        if branches:
            p = node['point']
            for j, color in branches:
                c = str(color).lower()
                visit(j, [(p,color)] + pins, f'({p},{c}) :: {current}')
            out.append(conclusion + f"splitPins {p} close{node['yes']}_0 close{node['no']}_0")
        elif contradiction is None:
            _, red, blue = plane(pins, [])
            live, _, _, actual = propagate(1, red, blue)
            assert not live and actual == node['leaf_fuel']
            out.append(conclusion + f'solveStripe 1 {actual} {current} (.leaf 0) {hex(red)} {hex(blue)} ' +
                       '(by decide +kernel) (by decide +kernel)')
        else:
            p = contradiction
            out.extend([conclusion + 'by', '  intro c _ _ agrees',
                        f'  have red : c {p} = true := agrees ({p},true) (by decide +kernel)',
                        f'  have blue : c {p} = false := agrees ({p},false) (by decide +kernel)',
                        '  rw [red] at blue', '  contradiction'])
        out.extend(reversed(proof))
        out.append(f'#print axioms close{i}_0')
        save(prefix+'N'+str(i), out, dependencies)

    visit(root, data['pins'], literal_list(data['pins']))
    save(data_name, definitions, ['FailedLiterals'])
    order = [data_name] + [prefix + 'N' + str(i) for i in range(len(nodes))]
    return {'trace_sha256':digest(trace), 'statistics':data['statistics'], 'root_theorem':f'{lean_namespace}.close{root}_0',
            'modules':modules, 'dependencies':imports, 'order':order,
            'source_bytes':sum((target / (name+'.lean')).stat().st_size for name in modules)}


def audit(trace, target, lean, cache):
    target.mkdir(parents=True, exist_ok=True)
    report = generate(trace, target)
    output = target / 'whole-probe-kernel.json'
    report['verified'] = {}
    for item in cache.glob('*.olean'):
        dst = target / item.name
        if not dst.exists():
            dst.symlink_to(item.resolve())
    def checkpoint():
        tmp = output.with_suffix('.tmp')
        tmp.write_text(json.dumps(report, indent=2) + '\n')
        os.replace(tmp, output)
    checkpoint()
    if lean is None:
        return
    for name in report['order']:
        source = target / (name+'.lean')
        cert = target / (name+'.bound.json')
        obj = target / (name+'.olean')
        inputs = {imp:digest(target / (imp+'.olean')) for imp in report['dependencies'][name]}
        prev = json.loads(cert.read_bytes()) if cert.is_file() else {}
        if not (obj.is_file() and prev.get('source_sha256') == digest(source) and
                prev.get('imports') == inputs and prev.get('olean_sha256') == digest(obj) and prev.get('exit') == 0):
            action = [sys.executable, str(experiments/'chunks'/'check_module.py'), '--lean', str(lean),
                      '--build', str(target), '--memory-mb', '1040', name]
            check = subprocess.run(action, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(check.stdout, end='', flush=True)
            prev = json.loads((target/(name+'.json')).read_bytes())
            prev['imports'] = inputs
            if check.returncode:
                report['failure'] = prev
                checkpoint()
                raise SystemExit(check.returncode)
            prev['olean_sha256'] = digest(obj)
            cert.write_text(json.dumps(prev, indent=2)+'\n')
        report['verified'][name] = prev
        checkpoint()
    print('Fully verified', report['root_theorem'], report['source_bytes'], flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('trace', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--cache', type=Path, default=packet/'core-cache')
    parser.add_argument('--lean', type=Path)
    args = parser.parse_args()
    audit(args.trace.resolve(), args.output.resolve(), args.lean, args.cache)
