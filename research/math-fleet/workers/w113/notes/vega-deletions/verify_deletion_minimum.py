"""Check the exact minimum number of core vertices to delete from the registered graphs."""
import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

IMPORTS = {
    'ThreeColors': ('fc6e57f5fabb083462c26a082074e5a97e2cf215',
                    'c5d808542c39169c106eb8a3f36192a8aa2d0b07f850dd8b740ae7f5906c72a0',
                    'cce7cc1f03c569060d13b3bf41c35220b3cfb7786f9c939e433eed126432ce79'),
    'ColumnEmbeddings': ('903347bc6afd6f46e5162fc56f2c6e911e50f114',
                         'e6207520a62273f3f361228cbbf189f4e48b4f10171557277591ff8e3a6c95eb',
                         '28c926cb8a0205a12ca3bddc124f29c0c5772fa80f73c0c71433772fb1e28684'),
}
THEOREMS = ['two_untouched', 'no_three_after_few_core_deletions',
            'minimum_core_deletions_for_three_colors']


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--work-dir', type=Path, required=True)
    parser.add_argument('--base-dir', type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument('--object-dir', type=Path, action='append', default=[])
    args = parser.parse_args()
    work = args.work_dir.resolve()
    work.mkdir(exist_ok=True, parents=True)
    source_dir = Path(__file__).resolve().parent
    env = dict(os.environ, LEAN_PATH=str(work))
    version = subprocess.check_output([args.lean, '--version'], text=True).strip()
    deps = {}
    for name, (commit, source_sha, object_sha) in IMPORTS.items():
        source = (args.base_dir if name == 'ThreeColors' else source_dir) / (name + '.lean')
        assert digest(source) == source_sha
        obj = work / (name + '.olean')
        reusable = next((d / obj.name for d in args.object_dir if (d / obj.name).is_file()), None)
        if reusable:
            assert digest(reusable) == object_sha
            obj.write_bytes(reusable.read_bytes())
        else:
            (work / source.name).write_bytes(source.read_bytes())
            subprocess.run([args.lean, '-j1', '-DautoImplicit=false', '-o', obj.name, source.name],
                           cwd=work, env=env, check=True)
        assert digest(obj) == object_sha
        deps[name] = {'commit':commit, 'source_sha256':source_sha, 'object_sha256':object_sha}
    name = 'ColumnDeletionMinimum'
    source = source_dir / (name + '.lean')
    raw = source.read_bytes()
    assert re.findall(rb'^import (\S+)$', raw, re.MULTILINE) == [b'ColumnEmbeddings', b'ThreeColors']
    assert not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b', raw)
    (work / source.name).write_bytes(raw)
    obj = work / (name + '.olean')
    obj.unlink(missing_ok=True)
    flags = ['-j1', '-DautoImplicit=false', '-o', obj.name, source.name]
    run = subprocess.run([args.lean, *flags], env=env, cwd=work, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    out = work / 'native-deletion-minimum.log'
    out.write_bytes(run.stdout)
    if run.returncode:
        raise SystemExit(run.stdout.decode(errors='replace'))
    output = ' '.join(run.stdout.decode().split())
    ax = {}
    for theorem in THEOREMS:
        m = re.search(re.escape("'VegaColumns." + theorem + "'") + r' depends on axioms: \[([^\]]*)\]', output)
        assert m, (theorem, output)
        ax[theorem] = [a.strip() for a in m.group(1).split(',')]
        assert set(ax[theorem]) <= {'propext', 'Classical.choice', 'Quot.sound'}
    receipt = {'compiler':version, 'flags':flags, 'source_sha256':digest(source), 'source_bytes':len(raw),
               'object_sha256':digest(obj), 'object_bytes':obj.stat().st_size, 'exit_code':run.returncode,
               'stdout_sha256':digest(out), 'original_imports':deps, 'theorem_axioms':ax}
    (work / 'native-deletion-minimum.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
