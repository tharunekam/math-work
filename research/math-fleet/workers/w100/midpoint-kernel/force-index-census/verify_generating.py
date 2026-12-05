"""Rebuild the force-count and generating-polynomial proofs, then inspect their axioms."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from verify import PIN, run

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', type=Path, required=True)
    parser.add_argument('--with-sharp-bound', action='store_true')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    lean = args.lean.resolve()
    version = subprocess.check_output([str(lean), '--version'], text=True).strip()
    assert PIN in version, version
    base = Path(__file__).resolve().parent
    modules = ['ForceIndexCensus', 'ForceGeneratingFunction']
    if args.with_sharp_bound:
        modules.append('ForceTailSharp')
    result = {'lean': version, 'modules': {}, 'root_axioms': {}}
    with tempfile.TemporaryDirectory(dir=base) as directory:
        tmp = Path(directory)
        env = {**os.environ, 'LEAN_PATH': str(tmp)}
        for mod in modules:
            source = (base / (mod + '.lean')).read_bytes()
            (tmp / (mod + '.lean')).write_bytes(source)
            seconds, _ = run(lean, ['--json', '-o', mod+'.olean', mod+'.lean'], tmp, env)
            result['modules'][mod] = {'sha256': hashlib.sha256(source).hexdigest(),
                                      'bytes': len(source), 'compile_seconds': seconds}
        roots = re.findall(r'^theorem (\w+)', source.decode(), re.M)
        commands = 'import '+modules[-1]+'\n' + ''.join(
            '#print axioms EuclideanMidpointRigidity.Jet.ForceCensus.' + name + '\n' for name in roots)
        seconds, logs = run(lean, ['--json', '--stdin'], tmp, env, commands)
        assert len(roots) == len(logs)
        for name, entry in zip(roots, logs):
            msg = ' '.join(entry['data'].split())
            assert '.ForceCensus.' + name + "'" in msg, msg
            if 'depends on axioms: [' in msg:
                axioms = msg.rsplit('[', 1)[1].rstrip(']').split(', ')
                assert not set(axioms) - {'propext', 'Classical.choice', 'Quot.sound'}, msg
            else:
                assert 'does not depend on any axioms' in msg, msg
                axioms = []
            result['root_axioms'][name] = axioms
        result['fresh_import_seconds'] = seconds
    args.output.write_text(json.dumps(result, ensure_ascii=False, indent=2)+'\n')
    print(result['modules'], len(result['root_axioms']), flush=True)

if __name__ == '__main__':
    main()
