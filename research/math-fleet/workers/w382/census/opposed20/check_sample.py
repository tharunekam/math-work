"""Cross-check the search on fixed borders by testing every one of the 23 remaining bits."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
population = Path(sys.argv[1]).resolve()
output = Path(sys.argv[2]).resolve()
output.mkdir(parents=True, exist_ok=True)
borders = [0, 15, 1587, 16365, 49531, 738947, 3266609, (1 << 22) - 1]
manifest = json.loads((population / 'manifest.json').read_bytes())

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def checked(command):
    result = subprocess.run(command, capture_output=True, text=True, check=True)
    if result.stderr:
        raise ValueError(result.stderr)
    return result.stdout

inputs = []
for chunk in manifest['chunks']:
    path = population / chunk['name']
    if digest(path) != chunk['sha256']:
        raise ValueError(path)
    inputs.extend([str(path), str(chunk['prior'])])

commands = []
versions = {}
for name in ['enumerate', 'reference']:
    source = root / (name + '.cpp')
    executable = output / name
    cmd = ['c++', '-std=c++20', '-O3', '-Wall', '-Wextra', '-Werror', str(source), '-o', str(executable)]
    commands.append(cmd)
    checked(cmd)
    versions[source.name] = digest(source)

cmd = [str(output / 'reference'), *inputs, *map(str, borders)]
commands.append(cmd)
reference = {row[0]: row[1:] for row in (list(map(int, line.split())) for line in checked(cmd).splitlines())}
if list(reference) != borders:
    raise ValueError('Oracle did not return all requested borders')
for border in borders:
    cmd = [str(output / 'enumerate'), *inputs, str(border), str(border + 1)]
    commands.append(cmd)
    row = list(map(int, checked(cmd).split()))
    if len(row) != 10 or row[:2] != [border, border + 1] or row[5:] != reference[border]:
        raise ValueError((border, row, reference[border]))
    print(border, reference[border], flush=True)

report = dict(exit_status=0, compiler=checked(['c++', '--version']).splitlines()[0],
              source_sha256=versions, manifest_sha256=digest(population / 'manifest.json'),
              columns=['physical_words','words_passing_separate_reverse_test','forward_pairs',
                       'pair_upper_after_separate_tests','word_sum_mod_2pow64'],
              borders=reference, commands=commands)
(output / 'sample.json').write_text(json.dumps(report, indent=2) + '\n')
