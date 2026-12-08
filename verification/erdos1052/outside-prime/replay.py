"""Rebuild and kernel-replay the outside-prime theorem in a new directory.

Use a checkout of math-work containing the proof, a built checkout of the pinned
formal-conjectures project, and its Lean 4.33.1 binaries on PATH. For example:
    python3 replay.py --repo /src/math-work --ref <source-commit> \
        --formal-project /src/formal-conjectures --output /tmp/outside-prime-clean
To work offline, supply --canonical-reduction /path/to/Erdos1052.erdos_1052.R1.lean.
The original predicate and the original balance identity are rebuilt from exact
source spans. Every research module is compiled in full and replayed in the kernel.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import urllib.request

FC_PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
OMA_PIN = 'c511a5052153ce46b8291ef9d7a1373eed75e86f'
MATHLIB_PIN = '0df444a360eaa60ab8c11dca51a86af692955474'
LEAN_PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
FC_FILE = 'FormalConjectures/ErdosProblems/1052.lean'
OMA_FILE = 'reductions/Erdos1052.erdos_1052.R1.lean'
OMA_MODULE = 'OMAReductions/R_Erdos1052_erdos_1052_R1'
MODULES = (
    'BinaryComponent53', 'LowestCoefficient', 'Common53Successor',
    'OutsideSuccessorProduct', 'OutsideCyclotomicDigit', 'OutsideSectorProduct',
    'OutsideSectorSelection', 'OutsidePrimeBalance', 'OutsidePrimeBinary',
    'OutsidePrimeSelection', 'OutsidePrimeCount', 'OutsidePrimePrimary',
    'UnitaryOutsidePrime53', 'UnitaryOutsidePrime53Refined',
)
IMPORTS = (
    'Mathlib.NumberTheory.LucasPrimality', 'Mathlib.Algebra.Ring.GeomSum',
    'Mathlib.Tactic.NormNum.Prime', 'Mathlib.Tactic.Ring',
    'Mathlib.Data.Nat.Factorization.Divisors', 'Mathlib.Algebra.BigOperators.Ring.Finset',
    'Mathlib.NumberTheory.Divisors',
)

def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])

def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + bytes(1) + data).hexdigest()

def checked_source(data, expected):
    if blob(data) != expected:
        raise ValueError(f'Expected source blob {expected}, got {blob(data)}')
    return data.decode()

def section(source, start, stop):
    first = source.index(start)
    return source[first:source.index(stop, first)]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', required=True, type=Path)
    parser.add_argument('--ref', required=True)
    parser.add_argument('--formal-project', required=True, type=Path)
    parser.add_argument('--canonical-reduction', type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    def write(path, data):
        file = output / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(data)
    repo = args.repo.resolve()
    fc = args.formal_project.resolve()
    revision = git(repo, 'rev-parse', '--verify', args.ref+'^{commit}').decode().strip()
    manifest = json.loads(git(fc, 'show', FC_PIN+':lake-manifest.json'))
    packages = fc / manifest['packagesDir']
    dependencies = {}
    paths = []
    for pkg in manifest['packages']:
        folder = packages / pkg['name']
        actual = git(folder, 'rev-parse', 'HEAD').decode().strip()
        if actual != pkg['rev']:
            raise ValueError(f"Wrong revision for {pkg['name']}: {actual}")
        dependencies[pkg['name']] = actual
        lib = folder / '.lake/build/lib/lean'
        if lib.is_dir():
            paths.append(str(lib))
    if dependencies['mathlib'] != MATHLIB_PIN:
        raise ValueError('Mathlib pin mismatch')
    lean = shutil.which('lean')
    checker = shutil.which('leanchecker')
    if not lean or not checker or Path(lean).parent != Path(checker).parent:
        raise ValueError('Place the pinned Lean and leanchecker binaries together on PATH')
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    if LEAN_PIN not in version:
        raise ValueError(version)
    predicate_blob = '8bf54d338ce698892379cac20cec50c8daa6f5c0'
    reduction_blob = '10c01c7ff558c9e08596993653aaa0a764ad4189'
    f = checked_source(git(fc, 'show', FC_PIN+':'+FC_FILE), predicate_blob)
    if args.canonical_reduction:
        original = args.canonical_reduction.read_bytes()
    else:
        url = 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/'+OMA_PIN+'/'+OMA_FILE
        with urllib.request.urlopen(url, timeout=60) as response:
            original = response.read()
    reduction = checked_source(original, reduction_blob)
    write('OutsideCanonicalImports.lean', ''.join('import '+s+'\n' for s in IMPORTS).encode())
    write(FC_FILE, ('import OutsideCanonicalImports\n\nnamespace Erdos1052\n\n'
        + section(f, '/-- A proper unitary', '/--\nAre there only')+'end Erdos1052\n').encode())
    ns = 'OMA.R_Erdos1052_erdos_1052_R1'
    write(OMA_MODULE+'.lean', ('import FormalConjectures.ErdosProblems.«1052»\n\nnamespace '+ns+'\n\n'
        + section(reduction, 'theorem mem_udiv', 'theorem prod_primeFactors_pow_self')
        + section(reduction, 'theorem prod_eq_two_mul', '-- A unitary perfect n has at most')
        + 'end '+ns+'\n').encode())
    source_hashes = {}
    for name in MODULES:
        path = 'lemmas/'+name+'.lean'
        source = git(repo, 'show', revision+':'+path)
        write(name+'.lean', source)
        source_hashes[path] = {'git_blob': blob(source), 'sha256': hashlib.sha256(source).hexdigest()}
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(output), *paths]), LEAN_NUM_THREADS='1')
    records = []
    def check(command):
        print(' '.join(command), flush=True)
        proc = subprocess.run(command, cwd=output, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(proc.stdout, end='', flush=True)
        proc.check_returncode()
        records.append({'command': [Path(command[0]).name, *command[1:]],
                        'exit_code': proc.returncode, 'stdout_stderr': proc.stdout})
        return proc.stdout
    order = ['OutsideCanonicalImports', FC_FILE[:-5], OMA_MODULE, *MODULES]
    for name in order:
        check([lean, '-j1', '-DElab.async=false', '-DwarningAsError=true',
               '-o', name+'.olean', name+'.lean'])
    declarations = ['UnitaryOutsidePrime53.outside_prime_bounds', 'UnitaryOutsidePrime53.binary_exponent_lower',
                    'UnitaryOutsidePrime53Refined.component_prime_bound']
    write('Audit.lean', ('import UnitaryOutsidePrime53\nimport UnitaryOutsidePrime53Refined\n'+''.join('#print axioms '+n+'\n' for n in declarations)).encode())
    audit = check([lean, '-j1', '-DwarningAsError=true', 'Audit.lean'])
    if audit.splitlines() != [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in declarations]:
        raise ValueError('Final theorem axiom audit mismatch')
    # Lean parses unescaped numeric CLI components as Name.num. Source-file
    # components, including the numeric problem filename, are Name.str.
    targets = ['.'.join('«'+c+'»' if c.isdigit() else c for c in name.split('/'))
               for name in order[1:]]
    kernel_output = check([checker, '-v', *targets])
    for target in targets:
        if 'replaying '+target not in kernel_output.splitlines():
            raise ValueError(f'Missing kernel replay for {target}')
    receipt = {'session': 'sess-20261208-0555-bf1e', 'research_revision': revision,
        'source_check': 'All research sources complete. Original FC predicate and OMA balance proof and dependencies taken from exact source spans.',
        'lean': version, 'formal_conjectures_revision': FC_PIN, 'formal_conjectures_blob': predicate_blob,
        'upstream_revision': OMA_PIN, 'upstream_blob': reduction_blob, 'lake_packages': dependencies,
        'research_sources': source_hashes, 'replay_script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'checks': records}
    write('receipt.json', (json.dumps(receipt, indent=2)+'\n').encode())

if __name__ == '__main__':
    main()

