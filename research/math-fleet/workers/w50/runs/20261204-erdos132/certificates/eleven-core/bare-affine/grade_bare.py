from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

folder = Path(__file__).resolve().parent
receipt = Path(sys.argv[1]).resolve()
receipt.mkdir(parents=True, exist_ok=True)
revision = subprocess.check_output(['git', '-C', str(folder), 'rev-parse', 'HEAD'], text=True).strip()
version = subprocess.check_output(['lean', '--version'], text=True).strip()
assert '4.33.1' in version and '819816b2' in version, version
for generator in ['emit_bare_affine.py', 'emit_bare_groups.py']:
    subprocess.run([sys.executable, str(folder / generator)], cwd=folder, check=True)
expected = {'Affine': 795, 'BareLongPairs': 30, 'Groups': 642}
results = {}
for prefix, expected_count in expected.items():
    pages = sorted(folder.glob(prefix+'*.lean'))
    count = 0
    for source in pages:
        src = source.read_bytes()
        names = re.findall(rb'^#print axioms (\w+)$', src, re.M)
        assert names and len(set(names)) == len(names), source
        cmd = ['lean', '-j1', '-o', source.stem+'.olean', source.name]
        run = subprocess.run(cmd, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out = run.stdout.decode()
        stdout_path = receipt / (source.stem + '.stdout')
        stdout_path.write_bytes(run.stdout)
        declared = re.findall(r"^'Erdos132\.[^.]+\.(\w+)' does not depend on any axioms$", out, re.M)
        valid = (run.returncode == 0 and [n.decode() for n in names] == declared
                 and len(out.splitlines()) == len(declared))
        item = {'revision': revision, 'lean': version, 'command': cmd, 'exit_status': run.returncode,
                'source_sha256': hashlib.sha256(src).hexdigest(),
                'stdout_sha256': hashlib.sha256(run.stdout).hexdigest(), 'axiom_free': len(declared),
                'stdout_file': stdout_path.name, 'passed': valid}
        (receipt / (source.stem+'.json')).write_text(json.dumps(item, indent=2)+'\n')
        print(json.dumps(item), flush=True)
        if not valid:
            print(out, flush=True)
            raise SystemExit(1)
        count += len(declared)
    assert count == expected_count, (prefix, count)
    results[prefix] = count
(receipt / 'summary.json').write_text(json.dumps({'revision': revision, 'lean': version,
    'axiom_free_declarations': results}, indent=2)+'\n')
