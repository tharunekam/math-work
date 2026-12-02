#!/usr/bin/env python3
"""Read-only, evidence-preserving reconciliation for mo-264127.R1.H1.
Uses the ordinary authenticated GitHub CLI; never writes a remote object or claim.
No automatic completion claim: official raw verdict and registry lifecycle need review.
"""
import argparse
import base64
import datetime as dt
import hashlib
import io
import json
import pathlib
import re
import shutil
import subprocess
import sys
import time
import urllib.parse
import urllib.request
import urllib.error
import zipfile

UP = 'lefttosolve2/open-math-agents'
FORK = 'tharunekam/open-math-agents'
TARGET = 'mo-264127.R1.H1'
PROOF = f'proofs/{TARGET}.lean'
OLD_RUN = 'manual-w04-20261202-mo264127-followthrough'
CONTROL = 'research/math-fleet/CONTROL.json'
PROTOCOL = 'research/math-fleet/docs/OPERATING_PROTOCOL.md'
PLANNER = 'research/math-fleet/tools/coordination.py'
CONTROL_REF = 'research/math-fleet-control'
WORKER_REF = 'research/math-fleet/w04'
HISTORICAL = 'research/math-fleet/workers/w04/runs/20261202T0733Z-mo264127-followthrough'
PRS = (110919, 111346, 112039)
EXPECTED_HANDLE = {110919:'i-kacba', 111346:'tpstearns', 112039:'Corcholog'}
FORK_SHA256 = '030fcf9aae327e46a98344865d7e9f1573eb6b0e29af94d2f7e7658dcfff94b3'
FORK_BLOB = '03813a7e57ea39e0c745d9d8083b89512ff460fb'
HISTORICAL_HEAD = '322bea2501e4f0daf85eaaebfaf9b50f1bbddcd5'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}

class StopReads(Exception):
    """An external read has failed: retain receipts, never retry automatically."""


def now():
    return dt.datetime.now(dt.timezone.utc)


def utc(value):
    t = dt.datetime.fromisoformat(value.replace('Z', '+00:00'))
    if t.tzinfo is None:
        raise ValueError('An explicit timezone offset is required')
    return t.astimezone(dt.timezone.utc)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode('ascii') + b'\0' + data).hexdigest()


def decode_content(obj):
    if obj.get('type') != 'file' or obj.get('encoding') != 'base64':
        raise ValueError('Expected a regular base64 GitHub contents response')
    data = base64.b64decode(''.join(obj['content'].split()), validate=True)
    if obj.get('size') != len(data) or obj.get('sha') != git_blob(data):
        raise ValueError('GitHub size or git blob hash mismatch')
    return data


def split_response(raw):
    """Parse gh api --include response. Only the first HTTP headers are expected."""
    m = re.match(rb'HTTP/[^\s]+[ \t]+(\d{3})(?:[^\r\n]*)\r?\n', raw)
    if not m:
        raise ValueError('Missing HTTP response status line')
    sep = re.search(rb'\r?\n\r?\n', raw)
    if not sep:
        raise ValueError('Missing HTTP response header terminator')
    lines = raw[:sep.start()].decode('utf-8', 'replace').splitlines()
    headers = {}
    for line in lines[1:]:
        if ':' in line:
            k, v = line.split(':', 1)
            headers[k.lower()] = v.strip()
    return int(m.group(1)), headers, raw[sep.end():]


def exact_records(obj, needles, path=()):
    """Find exact identifiers, retaining their paths and context (not guessed schema)."""
    result = []
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in needles or (isinstance(v, str) and v in needles):
                result.append({'path': list(path + (k,)), 'value': v,
                               'parent': obj if isinstance(v, str) else None})
            result.extend(exact_records(v, needles, path + (k,)))
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            if isinstance(v, str) and v in needles:
                result.append({'path': list(path + (i,)), 'value': v})
            result.extend(exact_records(v, needles, path + (i,)))
    return result


class Collector:
    def __init__(self, root, min_interval=3.0, max_pages=5):
        self.root = pathlib.Path(root)
        self.root.mkdir(parents=True, exist_ok=False)
        self.min_interval = min_interval
        self.max_pages = max_pages
        self.last = 0.0
        self.report = {'target':TARGET, 'started_utc':now().isoformat(),
                       'remote_writes':0, 'claims_acquired':0,
                       'request_log':[], 'findings':{}, 'complete':False,
                       'completion_note':'Human verification of raw checker provenance and exact registry lifecycle is required.'}
        self.save()

    def put(self, name, data):
        p = self.root / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)
        return {'file':str(p.relative_to(self.root)), 'bytes':len(data), 'sha256':sha256(data)}

    def json(self, name, obj):
        return self.put(name, (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False)+'\n').encode())

    def save(self):
        self.json('report.json', self.report)

    def log(self, record):
        self.report['request_log'].append(record)
        self.save()

    def pace(self):
        time.sleep(max(0, self.min_interval-(time.monotonic()-self.last)))
        self.last = time.monotonic()

    def stop(self, reason):
        self.report['stop_reason'] = reason
        self.save()
        raise StopReads(reason)

    def gh(self, endpoint, name, *, optional=False, binary=False):
        if not endpoint.startswith('/') or endpoint.startswith('//'):
            raise ValueError('Only GitHub REST relative paths are allowed')
        self.pace()
        try:
            p = subprocess.run(['gh','api','--method','GET','--include',endpoint],
                               capture_output=True, timeout=90, check=False)
        except (subprocess.TimeoutExpired, OSError) as e:
            self.log({'service':'github','endpoint':endpoint,'at':now().isoformat(), 'error':type(e).__name__})
            self.stop('GitHub read timed out or CLI unavailable; no automatic retry')
        try:
            status, headers, body = split_response(p.stdout)
        except ValueError:
            self.log({'service':'github','endpoint':endpoint,'at':now().isoformat(),
                      'exit':p.returncode,'stderr':p.stderr.decode('utf-8','replace')[:1500]})
            self.stop('Unparseable GitHub HTTP response; no automatic retry')
        rec = {'service':'github','endpoint':endpoint,'at':now().isoformat(),'http':status,
               'exit':p.returncode, 'rate_headers':{k:v for k,v in headers.items() if k.startswith('x-ratelimit-') or k=='retry-after'}}
        if 200 <= status < 300 and p.returncode == 0:
            rec['payload'] = self.put(name,body)
            self.log(rec)
            return (body if binary else json.loads(body)), headers
        rec['error'] = body[:1500].decode('utf-8','replace')
        self.log(rec)
        if status == 429 or status == 403 or status >= 500 or headers.get('retry-after'):
            self.stop(f'GitHub HTTP {status}; honor recorded Retry-After and fleet restrictions; no automatic retry')
        if optional and status in (404,410):
            return None, headers
        self.stop(f'GitHub HTTP {status}; incomplete evidence, no automatic retry')

    def site(self, url, name):
        if not url.startswith('https://lefttosolve.com/'):
            raise ValueError('Unexpected site origin')
        self.pace()
        try:
            req=urllib.request.Request(url, headers={'Accept':'application/json, text/plain, */*'})
            with urllib.request.urlopen(req, timeout=30) as f:
                body=f.read(32_000_001)
                if len(body)>32_000_000:
                    raise ValueError('Site response exceeds bounded size')
                self.log({'service':'lefttosolve','url':url,'at':now().isoformat(),'http':f.status,
                          'payload':self.put(name,body)})
                return body
        except urllib.error.HTTPError as e:
            self.log({'service':'lefttosolve','url':url,'at':now().isoformat(),'http':e.code,
                      'retry_after':e.headers.get('Retry-After')})
            if e.code in (403,429) or e.code>=500 or e.headers.get('Retry-After'):
                self.report['site_reads_stopped'] = True
                self.save()
        except (OSError,ValueError) as e:
            self.log({'service':'lefttosolve','url':url,'at':now().isoformat(),'error':str(e)[:400]})
            self.report['site_reads_stopped']=True
            self.save()
        return None

    def pages(self, endpoint, name, key=None, optional=False):
        items=[]
        for page in range(1,self.max_pages+1):
            sep='&' if '?' in endpoint else '?'
            result,h = self.gh(endpoint+sep+f'per_page=100&page={page}', f'{name}/page-{page}.json', optional=optional)
            if result is None:
                return items, False
            values=result if key is None else result.get(key)
            if not isinstance(values,list):
                raise ValueError('Unexpected paginated response shape')
            items.extend(values)
            if 'rel="next"' not in h.get('link',''):
                total=result.get('total_count') if isinstance(result,dict) else None
                return items,total is None or len(items)>=total
        return items,False

    def ref(self, repo, branch, name):
        obj,_=self.gh(f'/repos/{repo}/git/ref/heads/{urllib.parse.quote(branch,safe="/")}',name)
        return obj['object']['sha']

    def content(self, repo, path, ref, name, *, optional=False):
        obj,_=self.gh(f'/repos/{repo}/contents/{urllib.parse.quote(path,safe="/")}?ref={urllib.parse.quote(ref,safe="")}',
                      name+'.response.json',optional=optional)
        if obj is None:
            return None
        data=decode_content(obj)
        return {'ref':ref,'path':path,'git_blob':git_blob(data),**self.put(name,data)}

    def catalog(self):
        body=self.site('https://lefttosolve.com/join.txt','site/join.txt')
        if body is not None:
            self.report['findings']['join_rules_retrieved']=True
        if self.report.get('site_reads_stopped'):
            return
        for n,h in EXPECTED_HANDLE.items():
            body=self.site('https://lefttosolve.com/api/pending?handle='+urllib.parse.quote(h),f'site/pending-{n}.json')
            if body is not None:
                try:
                    obj=json.loads(body)
                    matching=[r for r in obj.get('submissions',[]) if r.get('id')==TARGET and r.get('pr')==n]
                    self.report['findings'][f'official_status_{n}']={'asOf':obj.get('asOf'),'records':matching,
                        'note':'No match in one snapshot is not proof of no submission.'}
                except (ValueError,AttributeError):
                    self.report['findings'][f'official_status_{n}']='Invalid JSON'
            self.save()
            if self.report.get('site_reads_stopped'):
                return
        body=self.site('https://lefttosolve.com/api/problems/'+TARGET,'site/catalog-h1.json')
        if body is not None:
            self.report['findings']['catalog_detail_retrieved']=True
            self.save()

    def proof(self):
        head=self.ref(UP,'main','upstream/main-ref.json')
        rec=self.content(UP,PROOF,head,'upstream/main-proof.lean')
        rec['same_as_fork'] = rec['git_blob']==FORK_BLOB and rec['sha256']==FORK_SHA256
        self.report['findings']['canonical_main_proof']=rec
        self.save()
        # The merge snapshot may differ from current main (e.g. later accepted replacement).
        return rec

    def registry(self):
        head=self.ref(FORK,CONTROL_REF,'registry/ref-before.json')
        control=self.content(FORK,CONTROL,head,'registry/CONTROL.json')
        self.report['findings']['control']=control
        obj=json.loads((self.root/control['file']).read_bytes())
        matches=exact_records(obj,{TARGET,'w04',OLD_RUN})
        self.json('registry/h1-w04-exact-matches.json',matches)
        self.report['findings']['registry_exact_matches']=len(matches)
        self.report['findings']['registry_revision']=obj.get('revision')
        self.save()
        self.content(FORK,PROTOCOL,head,'registry/OPERATING_PROTOCOL.md')
        self.content(FORK,PLANNER,head,'registry/coordination.py',optional=True)
        # Read ONLY the historical H1 run directory from the worker branch, not other runs.
        whead=self.ref(FORK,WORKER_REF,'registry/w04-ref.json')
        for ref,label in [(HISTORICAL_HEAD,'historical'),(whead,'current')]:
            listing,_=self.gh(f'/repos/{FORK}/contents/{HISTORICAL}?ref={ref}',f'registry/{label}-run-list.json',optional=True)
            if isinstance(listing,list):
                for item in listing:
                    p=item.get('path','')
                    if (item.get('type')=='file' and p.startswith(HISTORICAL+'/') and
                        (p.lower().endswith(('.json','.md','.txt','.sh','.py')) and item.get('size',0)<=1_000_000)):
                        filename=pathlib.PurePosixPath(p).name
                        self.content(FORK,p,ref,f'registry/{label}-run/{filename}',optional=True)
        after=self.ref(FORK,CONTROL_REF,'registry/ref-after.json')
        self.report['findings']['registry_ref_stable']=head==after
        self.report['findings']['registry_disposition']='Review the exact entries against the original protocol. Never reuse generation 8/2, never acquire H1 or w04, never apply the old finish proposal. No registry mutation attempted.'
        self.save()

    def pr(self,n):
        prefix=f'prs/{n}'
        pr,_=self.gh(f'/repos/{UP}/pulls/{n}',prefix+'/pr.json')
        sha=pr['head']['sha']; author=pr['user']['login']
        rec={'author':author,'head':sha,'state':pr.get('state'),'merged':pr.get('merged'),
             'merged_at':pr.get('merged_at'),'merge_commit':pr.get('merge_commit_sha'),
             'base':pr.get('base',{}).get('ref'), 'expected_author':author.lower()==EXPECTED_HANDLE[n].lower()}
        self.report['findings'][f'pr_{n}']=rec; self.save()
        files, complete=self.pages(f'/repos/{UP}/pulls/{n}/files',prefix+'/files')
        rec['file_listing_complete']=complete and len(files)==pr.get('changed_files')
        rec['exact_proof_changed']=any(f.get('filename')==PROOF and f.get('status')!='removed' for f in files)
        self.save()
        if n==110919 and rec['merged'] and rec['merge_commit']:
            merged=self.content(UP,PROOF,rec['merge_commit'],prefix+'/merged-proof.lean')
            rec['merged_proof']=merged
            main=self.report['findings'].get('canonical_main_proof')
            if main:
                rec['main_equals_merge_snapshot']=main['git_blob']==merged['git_blob'] and main['sha256']==merged['sha256']
            self.save()
            self.content(UP,'.github/workflows/check-proof.yml',rec['merge_commit'],prefix+'/check-proof.yml',optional=True)
            self.content(UP,'tools/verdict_one.sh',rec['merge_commit'],prefix+'/verdict_one.sh',optional=True)
        comments,ccomplete=self.pages(f'/repos/{UP}/issues/{n}/comments',prefix+'/comments')
        rec['comments_complete']=ccomplete
        runs,rcomplete=self.pages(f'/repos/{UP}/actions/runs?head_sha={sha}',prefix+'/runs','workflow_runs',optional=True)
        rec['head_filtered_runs_complete']=rcomplete
        checks,kcomplete=self.pages(f'/repos/{UP}/commits/{sha}/check-runs?filter=all',prefix+'/checks','check_runs',optional=True)
        rec['head_check_runs_complete']=kcomplete
        self.gh(f'/repos/{UP}/commits/{sha}/status',prefix+'/combined-status.json',optional=True)
        # Inspect exact-head workflow runs plus explicitly linked run IDs.
        # A link is a discovery hint only, never proof that the run checked this PR.
        linked=set()
        for c in comments:
            linked.update(re.findall(r'https://github\.com/lefttosolve2/open-math-agents/actions/runs/(\d+)',c.get('body') or ''))
        for c in checks:
            linked.update(re.findall(r'https://github\.com/lefttosolve2/open-math-agents/actions/runs/(\d+)',c.get('details_url') or ''))
        ids={int(r['id']) for r in runs}|{int(i) for i in linked}
        rec['discovered_workflow_run_ids']=sorted(ids)
        self.save()
        if len(ids)>12:
            rec['workflow_run_limit_exceeded']=True
            self.save()
        for rid in sorted(ids)[:12]:
            run,_=self.gh(f'/repos/{UP}/actions/runs/{rid}',f'{prefix}/run-{rid}.json',optional=True)
            if run is None:
                continue
            artifacts,acomplete=self.pages(f'/repos/{UP}/actions/runs/{rid}/artifacts',f'{prefix}/run-{rid}-artifacts','artifacts',optional=True)
            for a in artifacts:
                size=a.get('size_in_bytes')
                if a.get('expired') or not isinstance(size,int) or size>16_000_000:
                    continue
                aid=a['id']
                # No execution/extraction of downloaded contents.
                body,_=self.gh(f'/repos/{UP}/actions/artifacts/{aid}/zip',f'{prefix}/artifact-{aid}.zip',optional=True,binary=True)
                if body is None:
                    continue
                if len(body)>16_000_000:
                    self.stop('Downloaded artifact exceeds bounded size; preserved without inspection')
                with zipfile.ZipFile(io.BytesIO(body)) as z:
                    members=[{'name':i.filename,'bytes':i.file_size,'crc32':i.CRC} for i in z.infolist()]
                    self.json(f'{prefix}/artifact-{aid}-members.json',members)
                    budget=8_000_000
                    for i in z.infolist():
                        if i.filename.lower().endswith('.json') and i.file_size <= min(1_000_000,budget):
                            raw=z.read(i)
                            budget-=len(raw)
                            # Use a hash-derived filename, never a member path.
                            tag=sha256(i.filename.encode())[:16]
                            self.put(f'{prefix}/artifact-{aid}-json/{tag}.json',raw)
        rec['verdict_disposition']='Inspect exact-head official workflow identity, artifact contents, proof path and allowed axioms. Generic green checks or empty arrays do not establish a raw checker verdict.'
        self.save()

    def finish(self):
        self.report['ended_utc']=now().isoformat()
        self.save()
        files={str(p.relative_to(self.root)):sha256(p.read_bytes()) for p in sorted(self.root.rglob('*')) if p.is_file() and p.name!='SHA256SUMS.json'}
        self.json('SHA256SUMS.json',files)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', required=True, help='New local evidence directory')
    ap.add_argument('--not-before',required=True,help='Latest authorized fleet retry time, ISO 8601 with timezone; check for newer holds before running')
    ap.add_argument('--phase',choices=['all','catalog','proof','registry','prs'],default='all')
    args=ap.parse_args()
    if now()<utc(args.not_before):
        print('Fleet retry time has not arrived; no network requests were made.',file=sys.stderr)
        return 3
    if args.phase!='catalog' and not shutil.which('gh'):
        print('GitHub CLI is unavailable; no GitHub requests were made.',file=sys.stderr)
        return 3
    c=Collector(args.out)
    try:
        # Start with the smallest ordinary canonical read needed for verification.
        if args.phase in ('all','proof'):
            c.proof()
        if args.phase in ('all','prs'):
            c.pr(110919)
        if args.phase in ('all','registry'):
            c.registry()
        if args.phase in ('all','prs'):
            for n in (111346,112039):
                c.pr(n)
        if args.phase in ('all','catalog'):
            c.catalog()
        c.report['requested_collection_finished']=True
    except (StopReads,ValueError,KeyError,TypeError,zipfile.BadZipFile,OSError) as e:
        c.report['requested_collection_finished']=False
        c.report.setdefault('stop_reason',str(e))
    finally:
        c.finish()
    print(f'Evidence saved to {c.root / "report.json"}; no remote writes. Raw-verdict and registry review not auto-certified.')
    return 0 if c.report.get('requested_collection_finished') else 2

if __name__=='__main__':
    sys.exit(main())
