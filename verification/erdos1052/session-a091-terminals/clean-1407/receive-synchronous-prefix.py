"""Transfer a genuine completed Lake ancestor from the sibling's synchronous replay."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, shutil, subprocess, sys

root = Path(__file__).resolve().parent
formal = root / 'formal'
producer = root.parent / 'force127/fc-stock'
module = 'R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1'
path = 'reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean'
bindings = json.loads((root / 'results/source-bindings.json').read_bytes())
lib = Path('lib/lean/OMAReductions')
ir = Path('ir/OMAReductions')
source_base = producer / '.lake/build'
destination_base = formal / '.lake/build'
trace_rel = lib / (module + '.trace')
if not (source_base / trace_rel).exists():
    print('Waiting for authentic sibling Lake trace', file=sys.stderr)
    sys.exit(75)


def git(directory, *args):
    return subprocess.check_output(['git', '-C', str(directory), *args], text=True).strip()


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def blob(file):
    data = file.read_bytes()
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


assert git(root / 'canonical', 'rev-parse', 'HEAD') == bindings['candidate']
assert not git(root / 'canonical', 'status', '--porcelain')
for checkout in (formal, producer):
    assert git(checkout, 'rev-parse', 'HEAD') == bindings['FC']
    assert (checkout / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.33.1'
    assert all(git(checkout / '.lake/packages' / k, 'rev-parse', 'HEAD') == v
               for k, v in bindings['dependency_revisions'].items())
    assert blob(checkout / 'OMAReductions' / (module + '.lean')) == bindings['canonical_ancestors'][path]
assert blob(root / 'canonical' / path) == bindings['canonical_ancestors'][path]
for previous in ('R_Erdos1052_erdos_1052_R1', 'R_Erdos1052_erdos_1052_R1_H2_R1'):
    for extension in ('olean', 'trace'):
        relative = lib / (previous + '.' + extension)
        assert digest(source_base / relative) == digest(destination_base / relative)

trace = json.loads((source_base / trace_rel).read_bytes())
assert trace['synthetic'] is False
outputs = trace['outputs']
for extension, value, folder in [('olean', outputs['o'][0], lib), ('ilean', outputs['i'], lib), ('c', outputs['c'], ir)]:
    assert (source_base / folder / (module + '.' + extension)).stat().st_size > 0
    assert (source_base / folder / (module + '.' + extension + '.hash')).read_text().strip() == value.split('.')[0]
failed = root / 'exact-receipts/divisor-83'
assert json.loads((failed / 'prebuild-command.json').read_bytes())['exit'] == 1
assert 'exited with code 137' in (failed / 'prebuild.stdout').read_text()
setup = destination_base / ir / (module + '.setup.json')
if setup.exists() and not (failed / 'prebuild-failed.setup.json').exists():
    setup.rename(failed / 'prebuild-failed.setup.json')
paths = []
for folder in (lib, ir):
    for item in sorted((source_base / folder).glob(module + '.*')):
        if item.is_file() and item.suffix != '.trace' and not item.name.endswith('.setup.json'):
            paths.append(folder / item.name)
paths.append(trace_rel)
files = {}
for relative in paths:
    source = source_base / relative
    target = destination_base / relative
    if not target.exists():
        try:
            os.link(source, target)
        except OSError:
            shutil.copy2(source, target)
    source_digest = digest(source)
    assert digest(target) == source_digest
    files[str(relative)] = source_digest
result = {'utc': datetime.now(timezone.utc).isoformat(), 'canonical_base': bindings['base'],
          'candidate': bindings['candidate'], 'formal_conjectures': bindings['FC'],
          'source': path, 'canonical_git_blob': bindings['canonical_ancestors'][path],
          'producer': str(producer), 'lake_artifact_sha256': files}
(root / 'results/received-synchronous-prefix.json').write_text(json.dumps(result, indent=2)+'\n')
print('Transferred', len(files), 'verified artifacts')
