"""Bind a clean check to its actual upstream parent and Formal Conjectures checkout."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

TARGET = 'Erdos128.erdos_128'
TARGET_FILE = 'FormalConjectures/ErdosProblems/128.lean'
FORMAL_URL = 'https://github.com/google-deepmind/formal-conjectures'
FILES = ('tools/check.sh', 'tools/lint.py', 'tools/oma_audit.lean', 'tools/oma_stage.lean',
         'data/catalog.json')
PIN = re.compile('[0-9a-f]{40}')
RELEASE = re.compile(r'leanprover/lean4:v([0-9]+\.[0-9]+\.[0-9]+(?:-rc[0-9]+)?)')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(repo, *args):
    return subprocess.check_output(['git', '-C', str(repo), *args])


def identity(repo, ref, path):
    return git(repo, 'rev-parse', ref + ':' + path).decode().strip()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def target_meta(catalog):
    meta = catalog['meta']
    require(meta['upstream'].removesuffix('.git').rstrip('/') == FORMAL_URL and
            PIN.fullmatch(meta['upstreamCommit']), 'catalog has no canonical Formal Conjectures provenance')
    hits = [r for r in catalog['problems'] if r['id'] == TARGET]
    require(len(hits) == 1 and hits[0]['decl'] == TARGET and hits[0]['file'] == TARGET_FILE,
            'missing or ambiguous Erdos128 target')
    return meta['upstreamCommit'], {k: hits[0][k] for k in ('id', 'decl', 'module', 'file', 'lean')}


def checker_state(repo, revision):
    raw = {p: git(repo, 'show', revision + ':' + p) for p in FILES}
    catalog = json.loads(raw['data/catalog.json'])
    formal, target = target_meta(catalog)
    return {'commit': revision, 'tools_tree': identity(repo, revision, 'tools'),
            'catalog_blob': identity(repo, revision, 'data/catalog.json'),
            'file_sha256': {p: sha(data) for p, data in raw.items()},
            'formal': formal, 'target': target}


def stock_binding(repo, historical, parent, head):
    old = checker_state(repo, historical)
    active = checker_state(repo, parent)
    require(identity(repo, head, 'tools') == active['tools_tree'],
            'fork has modified the published upstream parent checker tree')
    require(identity(repo, head, 'data/catalog.json') == active['catalog_blob'],
            'fork has modified the published upstream parent catalog')
    require(old['target'] == active['target'], 'upstream Erdos128 catalog declaration changed')
    raw = git(repo, 'diff', '--no-renames', '--raw', '--no-abbrev', '-z', historical, parent,
              '--', 'tools', 'data/catalog.json')
    fields = raw.rstrip(b'\0').split(b'\0') if raw else []
    changes = []
    for metadata, path in zip(fields[::2], fields[1::2]):
        before_mode, after_mode, before, after, status = metadata.decode().lstrip(':').split()
        changes.append(dict(path=path.decode(), status=status, before=before, after=after,
                            before_mode=before_mode, after_mode=after_mode))
    return {'historical': old, 'active': active, 'changes': changes}


def formal_state(repo, revision):
    data = {p: git(repo, 'show', revision + ':' + p) for p in
            (TARGET_FILE, 'lean-toolchain', 'lake-manifest.json', 'lakefile.toml')}
    toolchain = data['lean-toolchain'].decode().strip()
    match = RELEASE.fullmatch(toolchain)
    require(match, 'unsupported active Lean distribution ' + toolchain)
    lock = json.loads(data['lake-manifest.json'])
    packages = {p['name']: {'url': p['url'], 'rev': p['rev']} for p in lock['packages']}
    require(len(packages) == len(lock['packages']) and all(PIN.fullmatch(p['rev']) for p in packages.values()),
            'uncertified dependency revision in Formal Conjectures manifest')
    mathlib = packages['mathlib']
    require(mathlib['url'].removesuffix('.git').rstrip('/') == 'https://github.com/leanprover-community/mathlib4',
            'unrecognized Mathlib dependency')
    return {'commit': revision, 'tree': git(repo, 'rev-parse', revision + '^{tree}').decode().strip(),
            'toolchain': toolchain, 'lean_version': match.group(1), 'mathlib': mathlib['rev'],
            'file_sha256': {p: sha(content) for p, content in data.items()}, 'locked_packages': packages}


def bind_formal(stock, repo):
    parent, historical = stock['active']['formal'], stock['historical']['formal']
    active = formal_state(repo, parent)
    original = active if parent == historical else formal_state(repo, historical)
    return {'active': active, 'historical': original}


def check_environment(repo, expected):
    require(git(repo, 'rev-parse', 'HEAD').decode().strip() == expected['commit'],
            'incorrect active Formal Conjectures commit')
    require(formal_state(repo, expected['commit']) == expected, 'active formal provenance differs')
    for path, digest in expected['file_sha256'].items():
        require(sha((Path(repo) / path).read_bytes()) == digest, 'modified formal source ' + path)
    for name, entry in expected['locked_packages'].items():
        pkg = Path(repo) / '.lake/packages' / name
        require(git(pkg, 'rev-parse', 'HEAD').decode().strip() == entry['rev'],
                'wrong active Lake dependency ' + name)
    version = subprocess.check_output(['lean', '--version'], cwd=repo, text=True).strip()
    require(re.search(r'\bversion ' + re.escape(expected['lean_version']) + r'(?=[, )]|$)', version),
            'runtime Lean differs from the active formal project: ' + version)
    return version


def probe_source(target):
    prefix = 'theorem ' + target['decl'].split('.')[-1] + ' :'
    require(target['lean'].startswith(prefix), 'unknown statement declaration syntax')
    return ('import ' + target['module'] + '\n\nexample :\n' + target['lean'][len(prefix):].strip() +
            ' := @' + target['decl'] + '\n')


def declaration_probe(repo, target, out):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    src = out / 'PublishedTarget.lean'
    src.write_text(probe_source(target))
    commands = [['lake', 'build', target['module']], ['lake', 'env', 'lean', str(src)]]
    for i, cmd in enumerate(commands):
        with (out / f'step-{i}.stdout').open('wb') as stdout, (out / f'step-{i}.stderr').open('wb') as stderr:
            subprocess.run(cmd, cwd=repo, stdout=stdout, stderr=stderr, check=True)
    return {'commands': commands, 'source_sha256': sha(src.read_bytes()),
            'outputs': {p.name:sha(p.read_bytes()) for p in sorted(out.iterdir())}}
