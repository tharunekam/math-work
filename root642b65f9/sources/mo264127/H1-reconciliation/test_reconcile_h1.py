import base64
import hashlib
import io
import zipfile
import json
import pathlib
import subprocess
import tempfile
import unittest
from unittest.mock import patch
import reconcile_h1 as m

class Tests(unittest.TestCase):
    def test_exact_git_blob(self):
        self.assertEqual(m.git_blob(b''),'e69de29bb2d1d6434b8b29ae775ad8c2e48c5391')
        self.assertEqual(m.git_blob(b'hello\n'),'ce013625030ba8dba906f756967f9e9ca394464a')
        source=b'import Mathlib\n-- exact byte test\n'
        obj={'type':'file','encoding':'base64','size':len(source),
             'sha':m.git_blob(source),'content':base64.encodebytes(source).decode()}
        self.assertEqual(m.decode_content(obj),source)
        obj['sha']='0'*40
        with self.assertRaises(ValueError):m.decode_content(obj)

    def test_exact_size(self):
        obj={'type':'file','encoding':'base64','size':2,'sha':m.git_blob(b'a'),'content':'YQ=='}
        with self.assertRaises(ValueError):m.decode_content(obj)

    def test_headers_and_body(self):
        r=b'HTTP/2 429 Too Many Requests\r\nRetry-After: 60\r\nContent-Type: application/json\r\n\r\n{"message":"busy"}'
        status,h,b=m.split_response(r)
        self.assertEqual(status,429);self.assertEqual(h['retry-after'],'60');self.assertEqual(json.loads(b)['message'],'busy')
        with self.assertRaises(ValueError):m.split_response(b'{"not":"http"}')

    def test_exact_registry_records(self):
        obj={'workers':{'w04':{'run_id':'new-run','generation':9}},'targets':{m.TARGET:{'stage':'accepted'}},'history':[{'id':m.OLD_RUN}]}
        hits=m.exact_records(obj,{m.TARGET,'w04',m.OLD_RUN})
        paths=[r['path'] for r in hits]
        self.assertIn(['workers','w04'],paths);self.assertIn(['targets',m.TARGET],paths);self.assertIn(['history',0,'id'],paths)

    def test_rate_limit_stops_without_retry(self):
        with tempfile.TemporaryDirectory() as tmp:
            c=m.Collector(pathlib.Path(tmp)/'out',min_interval=0)
            p=subprocess.CompletedProcess([],1,b'HTTP/2 429 Too Many Requests\nRetry-After: 120\n\n{"message":"busy"}',b'')
            with patch('reconcile_h1.subprocess.run',return_value=p) as fake:
                with self.assertRaises(m.StopReads):c.gh('/repos/example/repo','read.json')
                self.assertEqual(fake.call_count,1)
                self.assertIn('--method',fake.call_args.args[0]);self.assertIn('GET',fake.call_args.args[0])
            c.finish()
            data=json.loads((c.root/'report.json').read_bytes())
            self.assertFalse(data['complete']);self.assertEqual(data['remote_writes'],0)
            self.assertEqual(data['request_log'][0]['rate_headers']['retry-after'],'120')
            manifest=json.loads((c.root/'SHA256SUMS.json').read_bytes())
            for name,digest in manifest.items():self.assertEqual(hashlib.sha256((c.root/name).read_bytes()).hexdigest(),digest)

    def test_get_success_and_pinning(self):
        source=b'proof bytes\n';obj={'type':'file','encoding':'base64','size':len(source),'sha':m.git_blob(source),'content':base64.b64encode(source).decode()}
        result=b'HTTP/2 200 OK\nContent-Type: application/json\n\n'+json.dumps(obj).encode()
        with tempfile.TemporaryDirectory() as tmp:
            c=m.Collector(pathlib.Path(tmp)/'out',min_interval=0)
            with patch('reconcile_h1.subprocess.run',return_value=subprocess.CompletedProcess([],0,result,b'')) as fake:
                rec=c.content(m.UP,m.PROOF,'a'*40,'proof.lean')
                self.assertEqual(rec['sha256'],m.sha256(source));self.assertEqual((c.root/'proof.lean').read_bytes(),source)
                self.assertTrue(fake.call_args.args[0][-1].endswith('?ref='+'a'*40))
                self.assertEqual(fake.call_count,1)

    def test_optional_404_not_success(self):
        with tempfile.TemporaryDirectory() as tmp:
            c=m.Collector(pathlib.Path(tmp)/'out',min_interval=0)
            p=subprocess.CompletedProcess([],1,b'HTTP/2 404 Not Found\n\n{"message":"Not Found"}',b'')
            with patch('reconcile_h1.subprocess.run',return_value=p) as fake:
                rec,_=c.gh('/repos/example/repo','missing.json',optional=True)
                self.assertIsNone(rec);self.assertEqual(fake.call_count,1)
                self.assertFalse((c.root/'missing.json').exists())

    def test_end_to_end_mocked_canonical_proof_pr_and_registry(self):
        # Synthetic fixture only: none of these mocked bytes is upstream evidence.
        proof=b'import Mathlib\n-- fixture proof\n'
        registry={'revision':999,'workers':{'w04':{'generation':9,'run_id':'fixture-later-run'}},
                  'targets':{m.TARGET:{'stage':'accepted'}},'history':[{'id':m.OLD_RUN}]}
        base='a'*40; merge='b'*40; head='c'*40; control='d'*40; w04='e'*40
        rid=111; aid=222
        archive=io.BytesIO()
        with zipfile.ZipFile(archive,'w') as z:
            z.writestr('verdict.json',json.dumps({'target':m.TARGET,'result':'accepted','head':head,'axioms':sorted(m.AXIOMS)}))
        def response(value):
            body=value if isinstance(value,bytes) else json.dumps(value).encode()
            return subprocess.CompletedProcess([],0,b'HTTP/2 200 OK\n\n'+body,b'')
        def content(data):
            return response({'type':'file','encoding':'base64','size':len(data),'sha':m.git_blob(data),'content':base64.b64encode(data).decode()})
        def fake_run(args, **kwargs):
            self.assertEqual(args[0:5],['gh','api','--method','GET','--include'])
            ep=args[-1]
            if ep.endswith('/git/ref/heads/main'):return response({'object':{'sha':base}})
            if ep.endswith('/git/ref/heads/'+m.CONTROL_REF):return response({'object':{'sha':control}})
            if ep.endswith('/git/ref/heads/'+m.WORKER_REF):return response({'object':{'sha':w04}})
            if '/contents/'+m.PROOF+'?' in ep:return content(proof)
            if '/contents/'+m.CONTROL+'?' in ep:return content(json.dumps(registry).encode())
            if '/contents/'+m.PROTOCOL+'?' in ep:return content(b'fixture protocol')
            if '/contents/'+m.PLANNER+'?' in ep:return content(b'fixture planner')
            if '/contents/'+m.HISTORICAL+'?' in ep:return response([])
            if '/contents/.github/workflows/check-proof.yml?' in ep:return content(b'fixture workflow')
            if '/contents/tools/verdict_one.sh?' in ep:return content(b'fixture checker')
            if ep.endswith('/pulls/110919'):
                return response({'head':{'sha':head},'user':{'login':'i-kacba'},'state':'closed','merged':True,'merged_at':'fixture','merge_commit_sha':merge,'base':{'ref':'main'},'changed_files':1})
            if '/pulls/110919/files?' in ep:return response([{'filename':m.PROOF,'status':'added'}])
            if '/issues/110919/comments?' in ep:return response([])
            if '/actions/runs?head_sha=' in ep:return response({'total_count':1,'workflow_runs':[{'id':rid}]})
            if '/check-runs?' in ep:return response({'total_count':0,'check_runs':[]})
            if ep.endswith('/status'):return response({'state':'success'})
            if ep.endswith('/actions/runs/'+str(rid)):return response({'id':rid,'head_sha':head})
            if '/actions/runs/'+str(rid)+'/artifacts?' in ep:return response({'total_count':1,'artifacts':[{'id':aid,'expired':False,'size_in_bytes':len(archive.getvalue())}]})
            if ep.endswith('/actions/artifacts/'+str(aid)+'/zip'):return response(archive.getvalue())
            self.fail('Unexpected endpoint '+ep)
        with tempfile.TemporaryDirectory() as tmp:
            c=m.Collector(pathlib.Path(tmp)/'out',min_interval=0)
            with patch('reconcile_h1.subprocess.run',side_effect=fake_run):
                c.proof();c.pr(110919);c.registry();c.finish()
            f=c.report['findings']
            self.assertTrue(f['pr_110919']['main_equals_merge_snapshot'])
            self.assertTrue(f['pr_110919']['file_listing_complete'])
            self.assertTrue(f['registry_ref_stable']);self.assertEqual(f['registry_revision'],999)
            self.assertTrue((c.root/'prs/110919/artifact-222.zip').exists())
            self.assertFalse(c.report['complete']);self.assertEqual(c.report['remote_writes'],0)

    def test_no_write_endpoints_or_auto_certification(self):
        self.assertEqual(m.PRS,(110919,111346,112039))
        with tempfile.TemporaryDirectory() as tmp:
            c=m.Collector(pathlib.Path(tmp)/'out',min_interval=0)
            with self.assertRaises(ValueError):c.gh('https://example.org/','bad')
            self.assertFalse(c.report['complete'])
            self.assertEqual(c.report['claims_acquired'],0)

if __name__=='__main__':unittest.main()
