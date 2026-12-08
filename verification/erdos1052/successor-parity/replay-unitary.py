"""Check the concrete exponent exclusions and the general successor valuation rule.

Run with the registered Lean/Mathlib project environment. The prerequisite
extraction follows the independently replayed level-18-multiplier verifier.
The six original source blobs are verified before extracting their definitions
and complete proof bodies. Every research module is copied byte-for-byte.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import urllib.request
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', required=True, type=Path)
parser.add_argument('--work', required=True, type=Path)
parser.add_argument('--sources', type=Path)
args = parser.parse_args()
work_tree = args.work.resolve()
input_dir = args.sources.resolve() if args.sources else None
project = args.output.resolve()
project.mkdir(parents=True, exist_ok=False)
os.chdir(project)
Path('sources').mkdir()
Path('OMAReductions').mkdir()
Path('FormalConjectures/ErdosProblems').mkdir(parents=True)
work = 'tharunekam/math-work/5ac73b6a294a623955f97388b24001959d7b0e46/'
oma = 'lefttosolve2/open-math-agents/688c48fe95ba7b37479061ef2a411c9549fb66c4/'
fc = 'google-deepmind/formal-conjectures/9097e2f90e66d2f6244209cb1c07f7120d17ec53/'
folder = 'research/math-fleet/workers/w154/valuation53/'
deep = 'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1'
files = {
    '1052.lean': (fc + 'FormalConjectures/ErdosProblems/1052.lean', '8bf54d338ce698892379cac20cec50c8daa6f5c0'),
    'CanonicalFirst.lean': (oma + 'reductions/Erdos1052.erdos_1052.R1.lean', '10c01c7ff558c9e08596993653aaa0a764ad4189'),
    'CanonicalLast.lean': (oma + 'reductions/' + deep + '.lean', 'd4d484f850bae90c8f1949b38ccec57ce7ac4281'),
    'Repeated53Levels.lean': (work + folder + 'Repeated53Levels.lean', '95456554e3cf51df74272fadec2e7688e4425dea'),
    'UnitaryOrdinaryPaths.lean': (work + folder + 'UnitaryOrdinaryPaths.lean', '855c2f0c7be3cdf31ec796dff1ef3de647ed7880'),
    'Unitary53OddPaths.lean': (work + folder + 'Unitary53OddPaths.lean', '4a71bdadf27bfcc00e11ef37cb21642f421c043b'),
}
for file,(remote,expected_blob) in files.items():
    if input_dir:
        data = (input_dir/file).read_bytes()
    else:
        with urllib.request.urlopen('https://raw.githubusercontent.com/' + remote, timeout=60) as response:
            data = response.read()
    git_blob = hashlib.sha1(f'blob {len(data)}'.encode() + bytes(1) + data).hexdigest()
    if git_blob != expected_blob:
        raise ValueError(f'Source mismatch for {file}: expected {expected_blob}, got {git_blob}')
    (Path('sources')/file).write_bytes(data)
sources=Path('sources')
def source(name):return (sources/name).read_text()
def span(s,a,b):
    return s[s.index(a):s.index(b,s.index(a))]
def modules(*names):
    return ''.join('import '+n+'\n' for n in names)+'\n'
common=modules('Mathlib.NumberTheory.LucasPrimality','Mathlib.Algebra.Ring.GeomSum','Mathlib.Tactic.NormNum.Prime','Mathlib.Tactic.Ring','Mathlib.Data.Nat.Factorization.Divisors','Mathlib.Algebra.BigOperators.Ring.Finset','Mathlib.NumberTheory.Divisors')
Path('L18Imports.lean').write_text(common)
f=source('1052.lean')
Path('FormalConjectures/ErdosProblems/1052.lean').write_text('import L18Imports\n\nnamespace Erdos1052\n\n'+span(f,'/-- A proper unitary','/--\nAre there only')+'end Erdos1052\n')
f=source('CanonicalFirst.lean')
ns='OMA.R_Erdos1052_erdos_1052_R1'
Path('OMAReductions/R_Erdos1052_erdos_1052_R1.lean').write_text('import FormalConjectures.ErdosProblems.«1052»\n\nnamespace '+ns+'\n\n'+span(f,'theorem mem_udiv','theorem prod_primeFactors_pow_self')+span(f,'theorem prod_eq_two_mul','-- A unitary perfect n has at most')+'end '+ns+'\n')
f=source('CanonicalLast.lean')
mod='R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1'
ns='OMA.'+mod
matches=[re.search(r'^theorem '+decl+r'\b[\s\S]*?(?=\n\n)',f,re.M).group() for decl in ('mem_pf','odd_dvd','single_dvd','pair_dvd')]
Path('OMAReductions',mod+'.lean').write_text('import OMAReductions.R_Erdos1052_erdos_1052_R1\n\nnamespace '+ns+'\n\n'+'\n\n'.join(matches)+'\n\nend '+ns+'\n')
f=source('Repeated53Levels.lean')
Path('Repeated53Levels.lean').write_text(modules('L18Imports')+span(f,'namespace Repeated53Levels','theorem pow53_dvd')+'end Repeated53Levels\n')

from shutil import copyfile

for name in ('UnitaryOrdinaryPaths', 'Unitary53OddPaths'):
    copyfile(sources / (name + '.lean'), project / (name + '.lean'))

lemmas = work_tree / 'lemmas'
supplement = work_tree / 'verification/erdos1052/successor-parity'
research = {
    'ModThreeElementary': lemmas,
    'ModThreeRigidity': lemmas,
    'ModThreeComponents': lemmas,
    'SuccessorParity': lemmas,
    'BinaryReservation': supplement,
    'UnitarySuccessorParity': supplement,
    'FiveSuccessorExclusions': lemmas,
    'Binary26Supplier': lemmas,
    'UnitaryBinary53': supplement,
}
for module, directory in research.items():
    copyfile(directory / (module + '.lean'), project / (module + '.lean'))

version = subprocess.check_output(['lean', '--version'], text=True).strip()
if '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
    raise ValueError(f'Unexpected Lean compiler: {version}')
env = {**os.environ, 'LEAN_PATH': str(project) + os.pathsep + os.environ['LEAN_PATH']}
report = {'version': version, 'source_sha256': {}, 'checks': {}}
for module in research:
    report['source_sha256'][module] = hashlib.sha256(Path(module + '.lean').read_bytes()).hexdigest()

dependencies = ['L18Imports', 'FormalConjectures/ErdosProblems/1052',
                'OMAReductions/R_Erdos1052_erdos_1052_R1', 'OMAReductions/' + mod,
                'Repeated53Levels', 'UnitaryOrdinaryPaths', 'Unitary53OddPaths']
primary = ['FiveSuccessorExclusions']
binary_supply = ['ModThreeElementary', 'Binary26Supplier', 'UnitaryBinary53']
secondary = ['ModThreeElementary', 'ModThreeRigidity', 'ModThreeComponents',
             'SuccessorParity', 'BinaryReservation', 'UnitarySuccessorParity']

def check(label, command):
    print(' '.join(command), flush=True)
    result = subprocess.run(command, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, end='', flush=True)
    report['checks'][label] = {'command': command, 'exit_code': result.returncode, 'output': result.stdout}
    Path('verification.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    return result.returncode == 0

def compile_module(name):
    return check(name, ['lean', '-j1', '-DElab.async=false', '-DwarningAsError=true',
                         '-o', name + '.olean', name + '.lean'])

if not all(compile_module(name) for name in dependencies):
    raise SystemExit(1)

success = True
for chain in [primary, binary_supply, secondary]:
    if not all(compile_module(name) for name in chain):
        success = False
        continue
    name = chain[-1]
    success = check(name + '.kernel', ['leanchecker', '--fresh', '-v', name]) and success
raise SystemExit(0 if success else 1)
