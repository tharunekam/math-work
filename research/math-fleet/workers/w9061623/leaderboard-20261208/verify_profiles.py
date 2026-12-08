"""Confirm the first three new proof credits on the saved 08:55 UTC profile snapshot."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha1, sha256
from html import unescape
from pathlib import Path
from tempfile import NamedTemporaryFile
from urllib.error import HTTPError
from urllib.request import Request, urlopen
import argparse
import base64
import json
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parent
SITE = 'https://www.lefttosolve.com'
OWNER = 'tharunekam'
GITHUB = 'https://github.com/lefttosolve2/open-math-agents'
sha = lambda b: sha256(b).hexdigest()


def get(url):
    for attempt in range(4):
        try:
            with urlopen(Request(url, headers={'User-Agent': 'Math proof credit reconciliation'}), timeout=22) as response:
                return response.status, response.read()
        except HTTPError as exc:
            if exc.code == 404:
                return 404, exc.read()
            if attempt == 3:
                raise
            time.sleep(1 + attempt)
        except OSError:
            if attempt == 3:
                raise
            time.sleep(1 + attempt)


def as_json(url):
    status, raw = get(url)
    assert status == 200, (url, status)
    return json.loads(raw)


def plain(text):
    return ' '.join(unescape(re.sub('<[^>]+>', ' ', text)).split())


def verify(args):
    def git(*cmd):
        return subprocess.check_output(['git', '-C', args.git, *cmd], timeout=45)

    if args.replay:
        saved = json.loads(Path(args.replay).read_bytes())
        rows = [(v['problem'],v['path'],v['signed_receipt'],v['profile_time_utc'],v['awarded_points'],v['points_held']) for v in saved['proofs']]
        score_card = saved['profile_score_cards']
    else:
        source = (ROOT.parent / 'profile-0855.html').read_bytes()
        old = (ROOT.parent / 'profile-current.txt').read_bytes()
        html, baseline = source.decode(), old.decode()
        ids = re.findall(r'href="/c/([^/"]+)/tharunekam"', html)[:3]
        assert len(set(ids)) == 3 and not any(i in baseline for i in ids)
        assert '585 points 133 verified Lean proofs' in baseline and 'Rank #179 of 500' in baseline
        assert '122 reduction steps' in baseline and 'Points awarded 42 Points on hold 81' in baseline
        current = plain(html)
        assert '597 points 136 verified Lean proofs' in current and '125 reduction steps' in current
        assert 'Rank #178 of 500' in unescape(html) or 'Rank%20%23178%20of%20500' in html
        assert 'Points awarded 43 Points on hold 83' in current
        rows = []
        for problem in ids:
            path = f'proofs/{problem}.lean'
            seq = re.search(r'https://lefttosolve.com/r/(\d+)#' + re.escape(path), html).group(1)
            anchor = 'href="/c/' + problem + '/tharunekam"'
            position = html.index(anchor)
            fragment = plain(html[position:html.find('class="history-row"', position)])
            date = re.search(r'(2026-12-08 \d\d:\d\d UTC)', fragment).group(1)
            points = int(re.search(r'\+\s*(\d+)\s+pts', fragment).group(1))
            held = re.search(r'(\d+) on hold until', fragment)
            rows.append((problem, path, int(seq), date, points, int(held.group(1)) if held else 0))

        score_card = {'metric':'Public profile score card', 'previous':{'proofs':133,'reduction_steps':122,'points':585,'rank':179},
                      'snapshot_0855_utc':{'proofs':136,'reduction_steps':125,'points':597,'rank':178},
                      'old_profile_text_sha256':sha(old),'snapshot_html_sha256':sha(source)}
    def check(row):
        problem, path, seq, display_time, points, held = row
        receipt_url = f'{SITE}/r/{seq}'
        rec = as_json(receipt_url)
        assert rec['state'] == 'landed' and rec['handle'] == OWNER and rec['path'] == path
        assert sha(rec['line'].encode()) == rec['entryHash']
        parts = rec['line'].split()
        assert parts[:2] == ['r1', str(seq)] and parts[3:5] == [OWNER, path]
        blob, source_sha, landing = parts[5], parts[6], rec['landed']
        envelope_url = SITE + rec['submission']
        envelope = as_json(envelope_url)
        s = next(s for s in envelope['receipts'] if s['seq'] == seq)
        assert (s['handle'], s['gitBlob'], s['sha256'], s['landed'], s['state']) == (OWNER, blob, source_sha, landing, 'landed')
        assert s['entryHash'] == rec['entryHash'] and s['sigDigest'] == parts[8]
        signature = envelope['signature']
        binary = base64.b64decode(''.join(signature.splitlines()[1:-1]))
        assert sha(binary) == s['sigDigest'] and path in envelope['manifest'] and source_sha in envelope['manifest']
        with NamedTemporaryFile(dir=ROOT) as sig:
            sig.write(signature.encode()); sig.flush()
            run = subprocess.run(['ssh-keygen','-Y','check-novalidate','-n','lefttosolve-submit','-s',sig.name],
                                 input=envelope['manifest'].encode(),capture_output=True,check=True)
        signature_fingerprint = re.search(r'SHA256:[A-Za-z0-9+/]+', (run.stdout+run.stderr).decode()).group()
        for ref in {args.main, landing}:
            fields = git('ls-tree',ref,'--',path).decode().split()
            assert fields == ['100644','blob',blob,path], (ref,fields)
        proof = git('cat-file','blob',blob)
        assert sha(proof) == source_sha and sha1(b'blob '+str(len(proof)).encode()+b'\0'+proof).hexdigest() == blob
        message = git('show','-s','--format=%B',landing).decode()
        assert f'Receipt: {seq} {path} {OWNER} {rec["entryHash"]}' in message
        landing_time = git('show','-s','--format=%cI',landing).decode().strip()
        print(f'{seq}: signed manifest and canonical proof bytes verified',flush=True)
        cert_url = f'{SITE}/c/{problem}/{OWNER}'
        cert_http, cert = get(cert_url)
        certificate = {'url': cert_url, 'http_status': cert_http}
        if cert_http == 200:
            cert_text = cert.decode()
            assert problem in cert_text and OWNER in cert_text and f'/r/{seq}#{path}' in cert_text
            certificate['html_sha256'] = sha(cert)
        else:
            certificate['observation'] = ('The public profile links this certificate, but the certificate endpoint returned HTTP 404.' if points is not None else 'This later landing is outside the profile snapshot. Its certificate URL returned HTTP 404 when checked.')
        api_url = f'{SITE}/api/problems/{problem}'
        sol = as_json(api_url)['solution']
        assert sol is None and points is None or (sol['problem_id'] == problem and sol['polarity'] == 'proof')
        if sol and sol.get('handle'):
            assert sol['handle'] == OWNER and f'/r/{seq}#{path}' in sol['pr_url'] and (points is None or sol['points'] == points)
        return {'problem':problem, 'path':path, 'kind':'reduction step proof', 'profile_time_utc':display_time,
                'awarded_points':points, 'points_held':held, 'signed_receipt':seq,
                'receipt_url':receipt_url, 'landed':landing, 'landing_time_utc':landing_time,
                'landing_url':f'{GITHUB}/commit/{landing}', 'git_blob':blob, 'source_sha256':source_sha,
                'source_bytes':len(proof), 'canonical_file_url':f'{GITHUB}/blob/{args.main}/{path}',
                'receipt_chain_entry_sha256':rec['entryHash'], 'submission_url':envelope_url,
                'verified_manifest_ssh_key':signature_fingerprint, 'submitted_utc':rec['receivedAt'],
                'certificate':certificate, 'problem_api_url':api_url, 'problem_api_solution':sol}

    fourth = 'Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H4.R1.H1'
    with ThreadPoolExecutor(4) as pool:
        result = list(pool.map(check, rows + [(fourth,'proofs/'+fourth+'.lean',44176,None,None,None)]))
    further = result.pop()
    assert sum(row['awarded_points'] for row in result) == 12
    return {'checked_utc':datetime.now(timezone.utc).isoformat(),'handle':OWNER,
            'profile_url':f'{SITE}/a/{OWNER}', 'canonical_main':args.main,
            'profile_score_cards':score_card,
            'subsequent_landing_outside_profile_snapshot':further,
            'verification':'Canonical tree at the landing and the observed main, exact Git and SHA-256 bytes, commit receipt trailer, receipt entry hash, provider ledger state, and signed submission manifest verified independently. The certificate status is recorded separately.',
            'proofs':result}


if __name__ == '__main__':
    p=argparse.ArgumentParser();p.add_argument('--git',default='pr-read');p.add_argument('--main',required=True);p.add_argument('--replay',help='Prior verified.json in place of profile snapshots');p.add_argument('--output',type=Path,default=ROOT/'verified.json')
    options=p.parse_args()
    result=verify(options);out=options.output
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(out,sha(out.read_bytes()))
