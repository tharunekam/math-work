from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys

root = Path.cwd()
receipt = Path(sys.argv[1]).resolve()
receipt.mkdir(exist_ok=True)
env = {**os.environ, 'LEAN_PATH': os.pathsep.join([str(root), os.environ.get('LEAN_PATH', '')])}
modules = ["RamseySevenBase", *["RamseySevenPage%02d" % i for i in range(30)], "RamseySeven", "PlanarGram", "ExtensionAnchors","SingletonDistanceField","SingletonCircleCubes","SingletonTwoHeights","SingletonCircumradius","SingletonFieldSharp","SingletonFieldChart","SingletonPairCount","SingletonActualAnchors","SingletonFrozenLine","SingletonParallelBisectors","SingletonTwoAlternatives","SingletonDiamond","SingletonCanonical","SingletonRamseyGeometry", "SingletonClassUniqueness", "SingletonSquareClass", "SingletonReflection"]
version = subprocess.check_output(['lean', '--version'], text=True).strip()
if '4.33.1' not in version or '819816b2' not in version:
    raise SystemExit('Unexpected Lean: ' + version)
research_commit = (receipt / 'source.txt').read_text().strip()
passed = set()
status = {}
for module in modules:
    source = root / (module + '.lean')
    content = source.read_text()
    needs = [line.split()[1] for line in content.splitlines()
             if line.startswith('import ') and line.split()[1] in modules]
    if any(name not in passed for name in needs):
        status[module] = 'blocked by failed dependency'
        continue
    command = ['lean', '-j1', '-s', '65536', '-o', module+'.olean', source.name]
    process = subprocess.run(command, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             text=True, encoding='utf-8', errors='replace')
    output = process.stdout
    reports = [line for line in output.splitlines() if 'depends on axioms:' in line
               or 'does not depend on any axioms' in line]
    clean = process.returncode == 0 and len(reports) == content.count('#print axioms')
    clean = clean and all(marker not in output for marker in ['sorryAx', 'error:', 'warning:'])
    for line in reports:
        if 'depends on axioms:' in line:
            names = line.partition('depends on axioms:')[2].strip().strip('[]').split(',')
            clean = clean and {n.strip() for n in names} <= {'propext','Classical.choice','Quot.sound'}
    record = {'source': source.name, 'sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
              'research_commit': research_commit, 'lean': version, 'command': command,
              'exit_status': process.returncode, 'stdout': output, 'clean': clean}
    (receipt / (module+'.json')).write_text(json.dumps(record, indent=2)+'\n')
    print(module, process.returncode, output, flush=True)
    if clean:
        passed.add(module)
    status[module] = 'passed' if clean else 'failed'
(receipt / 'summary.json').write_text(json.dumps(status, indent=2)+'\n')
if len(passed) != len(modules):
    raise SystemExit(1)
