"""Count candidate 20-point halves with a fixed range of physical 22-site borders."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('population', type=Path)
parser.add_argument('output', type=Path)
parser.add_argument('first', type=int)
parser.add_argument('end', type=int)
args = parser.parse_args()
root = Path(__file__).resolve().parent
population = args.population.resolve()
out = args.output.resolve()
out.mkdir(parents=True, exist_ok=True)
if not (0 <= args.first < args.end <= 2**22):
    parser.error('expected a nonempty subinterval of the 22-bit borders')

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def checked(command):
    result = subprocess.run(command, text=True, capture_output=True, check=True)
    if result.stderr:
        raise ValueError(result.stderr)
    return result.stdout

source = root / 'enumerate.cpp'
binary = out / 'enumerate'
compile_command = ['c++', '-std=c++20', '-O3', '-Wall', '-Wextra', '-Werror', str(source), '-o', str(binary)]
checked(compile_command)
manifest = json.loads((population / 'manifest.json').read_bytes())
command = [str(binary)]
for chunk in manifest['chunks']:
    path = population / chunk['name']
    if digest(path) != chunk['sha256']:
        raise ValueError(path)
    command.extend([str(path), str(chunk['prior'])])
command.extend([str(args.first), str(args.end)])
start = time.monotonic()
stdout = checked(command)
keys = ['first','end','fronts_passing_first_test','fronts_with_words','suffix_nodes','physical_words',
        'words_passing_separate_reverse_test','forward_pairs','pair_upper_after_separate_tests',
        'word_sum_mod_2pow64']
values = list(map(int, stdout.split()))
if len(values) != len(keys) or values[:2] != [args.first, args.end]:
    raise ValueError(stdout)
receipt = dict(compiler=checked(['c++','--version']).splitlines()[0], compile=compile_command, command=command,
               manifest_sha256=digest(population/'manifest.json'), source_sha256=digest(source),
               header_sha256=digest(root/'census.hpp'), values=dict(zip(keys,values)), stdout=stdout,
               stderr='', exit_status=0, seconds=round(time.monotonic()-start,3))
(out / f'fronts-{args.first}-{args.end}.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(stdout, end='', flush=True)
