"""Offline fixture tests. Nothing is submitted and no Lean proof is compiled."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import verify as v

HERE = Path(__file__).resolve().parent
STAMP = '2026-01-01T00:00:00Z'


def repo(p):
    p.mkdir()
    subprocess.run(['git', '-C', p, 'init', '-q'], check=True)
    subprocess.run(['git', '-C', p, '-c', 'user.name=fixture', '-c', 'user.email=fixture@localhost',
                    'commit', '--allow-empty', '-q', '-m', 'fixture'], check=True)


class DriverTest(unittest.TestCase):
    def test_request(self):
        request = {'target': v.TARGET, 'mode': 'root', 'source': 'Candidate.lean', 'sha256': 'a'*64}
        v.valid_request(request)
        lemma = {**request, 'mode': 'lemma', 'goal': 'Expected.lean', 'goal_sha256': 'b'*64, 'declaration': 'W28.Phi.Pattern'}
        v.valid_request(lemma)
        for change in [{'source':'../payload.lean'}, {'goal_sha256':'bad'}, {'mode':'step'}, {'target':'else'},
                       {'declaration':'Other.name'}, {'goal':'Candidate.lean'}, {'unexpected':1}]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                v.valid_request({**lemma, **change})

    def test_exact_candidate(self):
        with tempfile.TemporaryDirectory(dir=HERE) as d:
            base = Path(d)
            a, b = base/'evidence', base/'checker'
            repo(a); repo(b)
            data = b'Git object plumbing fixture, deliberately not a Lean candidate.\n'
            (a/'fixture').write_bytes(data)
            subprocess.run(['git', '-C', a, 'add', 'fixture'], check=True)
            subprocess.run(['git','-C',a,'-c','user.name=fixture','-c','user.email=fixture@localhost',
                            'commit','-qm','fixture data'], check=True)
            raw, oid = v.git_blob(a,'HEAD','fixture',128)
            parent = v.git(b,'rev-parse','HEAD')
            with patch.multiple(v, CHECKER=b, EVIDENCE=a, UPSTREAM=parent):
                head = v.stage_root(raw, oid)
                self.assertEqual(v.git(b,'rev-parse',head+'^'),parent)
                self.assertEqual(v.git(b,'diff','--name-only',parent,head),v.PROOF)
                self.assertEqual((b/v.PROOF).read_bytes(),data)
                with self.assertRaises(ValueError):
                    v.stage_root(raw,oid)

    def test_root_scope(self):
        lint = dict(file=v.PROOF, problem=v.TARGET, type='proof', polarity='proof', theorem='OMA.solution',
                    target='type_of% @'+v.TARGET,imports=v.MODULE,ok=True)
        result = {**lint, 'verdict':'accepted', 'errors':[], 'reason':'kernel accepted; axioms within propext, Classical.choice, Quot.sound'}
        v.root_identity(result,lint)
        for change in [{'type':'step'},{'polarity':'disproof'},{'errors':['test']},{'imports':'Mathlib'},
                       {'target':'other'},{'theorem':'OMA.disproof'}, {'verdict':'rejected'}]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                v.root_identity({**result,**change},lint)

    def test_lemma_audit(self):
        def line(text,n,filename='W28Audit.lean'):
            return json.dumps(dict(fileName=filename,severity='information',pos=dict(line=n,column=0),data=text))
        def check(lines): return v.axiom_audit('\n'.join(lines).encode(),'W28.Pattern','marker','W28Audit.lean',17)
        marker, report = line('marker',17), line("'W28.Pattern' depends on axioms: [propext, Quot.sound]",18)
        self.assertEqual(check([marker,report]),['propext','Quot.sound'])
        self.assertEqual(check([marker,line("'W28.Pattern' does not depend on any axioms",18)]),[])
        for bad in [[report,marker],[marker,marker,report],[marker,report,report],
                    [marker,line("'W28.Pattern' depends on axioms: [sorryAx]",18)],
                    [marker,line("'W28.Pattern' does not depend on any axioms",18,'spoof.lean')]]:
            with self.assertRaises(ValueError): check(bad)

    def test_workflow_pin(self):
        file = (HERE/'w28-erdos50-check.yml').read_text()
        self.assertIn(hashlib.sha256((HERE/'verify.py').read_bytes()).hexdigest(),file)
        self.assertIn('paths: ['+v.REQUEST+']',file)
        self.assertEqual(file.count('persist-credentials: false'),3)
        for value in (v.FORMAL,v.UPSTREAM,v.COMPILER,v.MATHLIB,v.ARCHIVE):self.assertIn(value,file)
        self.assertNotIn('pull_request_target',file)


if __name__=='__main__': unittest.main()
