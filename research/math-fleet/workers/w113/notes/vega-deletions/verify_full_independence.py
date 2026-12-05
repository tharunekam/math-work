"""Replay the all-index full Vega independence-number certificate with Lean 4.33.1."""
import argparse
import hashlib
import json
import lzma
import os
import subprocess
from pathlib import Path

PREDECESSORS = {
    'ColumnEmbeddings': ('903347bc6afd6f46e5162fc56f2c6e911e50f114',
                         '28c926cb8a0205a12ca3bddc124f29c0c5772fa80f73c0c71433772fb1e28684'),
    'CoreIndependentArc': ('6284ed59d8d76938a743c01abf26ffb2fce0901f',
                           '59a0ba2e508b2408861983bc19b186b5512b2f8408b545464c760dabf0f9ce39'),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--work-dir', required=True, type=Path)
    args = parser.parse_args()
    src = Path(__file__).resolve().parent
    work = args.work_dir.resolve()
    work.mkdir(exist_ok=True, parents=True)
    imports = {}
    for name, (commit, expected) in PREDECESSORS.items():
        data = lzma.decompress((src / (name + '.olean.xz')).read_bytes())
        assert digest(data) == expected
        (work / (name + '.olean')).write_bytes(data)
        imports[name] = {'commit':commit, 'object_sha256':expected}
    name = 'FullIndependenceNumber'
    source = (src / (name + '.lean')).read_bytes()
    (work / (name + '.lean')).write_bytes(source)
    target = work / (name + '.olean')
    target.unlink(missing_ok=True)
    flags = ['-j1', '-DautoImplicit=false', '-o', target.name, name + '.lean']
    r = subprocess.run([args.lean, *flags], cwd=work, env=dict(os.environ, LEAN_PATH=str(work)),
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (work / 'native-full-independence.log').write_bytes(r.stdout)
    if r.returncode:
        raise SystemExit(r.stdout.decode(errors='replace'))
    declarations = ['VegaColumns.full_independent_cardinality', 'VegaColumns.full_independence_number']
    axioms = ['propext', 'Classical.choice', 'Quot.sound']
    expected = ''.join("'" + t + "' depends on axioms: [" + ', '.join(axioms) + "]\n" for t in declarations)
    assert r.stdout.decode() == expected
    data = target.read_bytes()
    result = {'lean':subprocess.check_output([args.lean,'--version'],text=True).strip(),
              'flags':flags, 'exit_code':r.returncode, 'imports':imports,
              'source_sha256':digest(source), 'source_bytes':len(source),
              'object_sha256':digest(data), 'object_bytes':len(data),
              'stdout_sha256':digest(r.stdout), 'theorems':declarations, 'axioms_for_both':axioms}
    (work / 'native-full-independence.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
