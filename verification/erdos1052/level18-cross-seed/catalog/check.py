"""Replay the reduction and its dependent proof on successive clean upstream commits."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

PARENT = 'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1'
RID = PARENT + '.R1'
FILES = ('reductions/' + RID + '.lean', 'proofs/' + RID + '.H1.lean')
TARGETS = ('OMA.R_' + PARENT.rsplit('.', 1)[0].replace('.', '_') + '.H1', 'OMA.R_' + RID.replace('.', '_') + '.H1')
NAMES = ('OMA.R_' + RID.replace('.', '_') + '.main', 'OMA.solution')
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}
PACKET = Path(__file__).resolve().parent

def git(directory, *args):
    return subprocess.check_output(['git', *args], cwd=directory, text=True).strip()

def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout', type=Path)
    parser.add_argument('formal', type=Path)
    parser.add_argument('results', type=Path)
    parser.add_argument('base')
    args = parser.parse_args()
    checkout, formal, results = (p.resolve() for p in (args.checkout, args.formal, args.results))
    results.mkdir(parents=True, exist_ok=True)
    if git(checkout, 'rev-parse', 'HEAD') != args.base:
        raise ValueError('checkout must start at the exact requested upstream base')
    if git(checkout, 'diff', '--cached', '--name-only') or git(checkout, 'diff', '--name-only'):
        raise ValueError('checker tree contains changes')
    pin = json.loads((checkout/'data/catalog.json').read_text())['meta']['upstreamCommit']
    assert git(formal, 'rev-parse', 'HEAD') == pin
    mathlib = git(formal/'.lake/packages/mathlib', 'rev-parse', 'HEAD')
    assert mathlib == '0df444a360eaa60ab8c11dca51a86af692955474'
    env = dict(os.environ, OMA_FC=str(formal), OMA_CHECK_GIT_SOURCE='1')
    lean = subprocess.check_output(['lean', '--version'], env=env, text=True).strip()
    assert '4.33.1' in lean and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in lean
    record = {'base': args.base, 'formal': pin, 'mathlib': mathlib, 'lean': lean, 'files': []}
    tip = args.base
    def save():
        (results/'summary.json').write_text(json.dumps(record, indent=2)+'\n')
    save()
    for i, path in enumerate(FILES):
        if git(checkout, 'ls-tree', tip, '--', path):
            raise ValueError('path already exists on the parent: ' + path)
        dst = checkout/path
        dst.parent.mkdir(exist_ok=True)
        shutil.copyfile(PACKET/path, dst)
        git(checkout, 'add', '--sparse', '--', path)
        git(checkout, '-c', 'user.name=tharunekam', '-c', 'user.email=tharunekam@users.noreply.github.com',
            'commit', '-qm', '[problem-Erdos1052.erdos_1052][sess-20261208-0432-5ef6] '+
            ('reduce the least-prime bound using cofactor exclusions' if i==0 else 'prove the level-18 cofactor exclusions'))
        head = git(checkout, 'rev-parse', 'HEAD')
        assert git(checkout, 'rev-parse', 'HEAD^') == tip
        assert git(checkout, 'diff', '--name-status', tip, head) == 'A\t'+path
        data = dst.read_bytes()
        label = path.split('/')[0]
        one = {'file': path, 'sha256': sha256(data).hexdigest(), 'blob': git(checkout, 'rev-parse', 'HEAD:'+path),
               'parent': tip, 'commit': head, 'commands': []}
        record['files'].append(one)
        vd = results/(label+'-verdict.json')
        for name, command in [('checkout', ['python3','-I','tools/proof_checkout.py',path]),
                              ('lint', ['python3','-I','tools/lint.py',path,'data/catalog.json']),
                              ('check', ['bash','tools/check.sh',path,str(vd)])]:
            cp = subprocess.run(command, cwd=checkout, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            (results/(label+'-'+name+'.stdout')).write_bytes(cp.stdout)
            (results/(label+'-'+name+'.stderr')).write_bytes(cp.stderr)
            one['commands'].append({'argv':command,'exit':cp.returncode})
            save()
            if cp.returncode:
                print(cp.stdout.decode(errors='replace')[-3500:],cp.stderr.decode(errors='replace')[-3500:])
                if vd.is_file():print(vd.read_text()[-7000:])
                cp.check_returncode()
        v = json.loads(vd.read_bytes())
        assert v['verdict'] == 'accepted' and v['ok'] and v['target'] == TARGETS[i] and v['theorem'] == NAMES[i], v
        # check.sh has its own axiom gate. Read its named axiom report into the public receipt.
        assert not re.search(r'(?m)^.*:\d+:\d+: warning:', v['log']), v['log']
        tail = ' '.join(re.split(r'(?m)^OMA_AUDIT_[0-9a-f]{32}$',v['log'])[-1].split())
        match = re.fullmatch("'"+re.escape(NAMES[i])+"' (?:does not depend on any axioms|depends on axioms: \\[([^\\]]*)\\])",tail)
        assert match, tail
        deps = match[1].split(', ') if match[1] else []
        assert set(deps) <= ALLOWED
        one.update(verdict='accepted',target=TARGETS[i],axioms=deps)
        save()
        tip = head
        print(label, head, 'accepted', flush=True)
    record['all_passed'] = True
    save()

if __name__ == '__main__':
    run()
