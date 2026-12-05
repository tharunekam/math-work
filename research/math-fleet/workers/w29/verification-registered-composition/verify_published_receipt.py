"""Verify the registered-family composition outputs against GitHub's artifact digests."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha1, sha256
from io import BytesIO
from pathlib import Path
from tempfile import NamedTemporaryFile
from urllib.request import Request, urlopen
from zipfile import ZipFile
import json
import re


def digest(data):
    return sha256(data).hexdigest()


def git_blob(data):
    return sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def fetch_zip(artifact, destination):
    url = 'https://nightly.link/tharunekam/math-work/actions/artifacts/' + str(artifact['id']) + '.zip'
    with urlopen(Request(url, headers={'User-Agent':'W29-registered-family-artifact-readback'}), timeout=120) as source:
        got = sha256()
        while part := source.read(1 << 20):
            got.update(part)
            destination.write(part)
    assert got.hexdigest() == artifact['digest'].removeprefix('sha256:'), 'GitHub digest mismatch'
    destination.seek(0)


def validate(artifacts, out, registered_layout, expected_commit, expected_run):
    registered_layout_bytes = registered_layout.read_bytes()
    layout_sha = digest(registered_layout_bytes)
    assert layout_sha == 'dd38b81d9a58c7aec76c9ffccaf7172cb125b75c44b633145959c7756aea59f2'
    layout_rows = {r['upstream_path']: r for r in json.loads(registered_layout_bytes)['files']}
    assert len(layout_rows) == 14

    proof_artifact = next(x for x in artifacts if 'registered-composition-probe' in x['name'])
    with NamedTemporaryFile() as fd:
        fetch_zip(proof_artifact, fd)
        with ZipFile(fd) as outer:
            payload = outer.read(next(p for p in outer.namelist() if p.endswith('probe-receipt.zip')))
    out.mkdir(exist_ok=True, parents=True)
    (out/'probe-receipt.zip').write_bytes(payload)
    with ZipFile(BytesIO(payload)) as z:
        paths = z.namelist()
        assert len(paths) == len(set(paths))
        checks = dict((f, h) for h, f in (l.split('  ', 1) for l in z.read('SHA256SUMS').decode().splitlines()))
        assert set(checks) == set(paths) - {'SHA256SUMS'}
        for path, expected in checks.items():
            assert digest(z.read(path)) == expected, path
        read = lambda p:json.loads(z.read(p))
        result = read('probe-result.json')
        assert result['github_sha'] == expected_commit and int(result['github_run_id']) == expected_run
        assert proof_artifact['name'].endswith(expected_commit+'-'+str(result['github_run_attempt']))
        request = read('probe_request.json')
        m = read('composition-manifest.json')
        assert layout_sha == m['filing_layout_sha256'] and set(m['files']) == set(layout_rows)
        assert digest(z.read('composition-manifest.json')) == request['manifest_sha256']
        assert request['source_sha256'] == '057d993400a71de13e4676d49c089eb395d9bc6612b7eb31d3174c8ffa650cfc'
        assert digest(z.read('probe.lean')) == m['final_source_sha256'] == request['source_sha256']
        target = z.read('canonical-inputs/statements/mo-361229.lean')
        assert git_blob(target) == m['canonical_statement']['git_blob'] == '0ec1853d52ffe5390d61cb3945f2c1a89d3907ef'
        assert len(m['files']) == 14 and m['leaves'] == 9 and m['reductions'] == 5
        originals = {}
        for path, row in m['files'].items():
            source = layout_rows[path]
            assert source['bytes'] == row['original_bytes'] and source['sha256'] == row['original_sha256']
            assert source['source'] == row['candidate_source']
            body = z.read(row['output_path'])
            assert digest(body) == row['output_sha256'] == request['research_modules'][row['output_path']]
            edits = row['edits_as_zero_based_original_byte_ranges']
            shift = sum(len(e['insert_ascii'].encode()) for e in edits)
            for e in reversed(edits):
                buf = e['insert_ascii'].encode('ascii')
                assert e['start'] == e['end']
                shift -= len(buf)
                offset = e['start'] + shift
                assert body[offset:offset+len(buf)] == buf
                body = body[:offset] + body[offset+len(buf):]
            assert digest(body) == row['original_sha256'] and git_blob(body) == row['original_git_blob']
            originals[path] = row['original_sha256']
        invocation = read('research-lean.invocation.json')
        stdout = [json.loads(l) for l in z.read('research-lean.stdout.log').splitlines() if l.strip()]
        errors = [d for d in stdout if d.get('severity') == 'error']
        stderr = z.read('research-lean.stderr.log').decode()
        markers = re.findall(r'^W29_MODULE_(OK|FAILED) ([A-Za-z0-9_/]+)$', stderr, re.M)
        assert len(set(n for _, n in markers)) == len(markers)
        compiled = read('research-module-identities.json')
        success = invocation['exit_code'] == 0 and result.get('registered_family_composed') is True
        root = m['final_declaration']; actual_reports = [d['data'] for d in stdout if d.get('severity') == 'information' and "'"+root+"' depends on axioms:" in d.get('data','')]
        if success:
            assert not invocation['timed_out'] and not errors and result['compiler_success'] and not result['official_checked']
            assert markers == [('OK', n) for n in m['modules_in_build_order']]
            assert len(actual_reports) == 1 and actual_reports == result['final_axioms']
            names = re.search(r'depends on axioms:\s*\[([^\]]*)\]',actual_reports[0],re.S)
            assert names and {a.strip() for a in names[1].split(',')} == {'propext','Classical.choice','Quot.sound'}
            assert read('runtime-before.json') == read('runtime-after.json')
            assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in result['lean_version']
            assert result['checker_commit'] == request['checker_commit'] == '2ca7d2f4845b4991546c3ccb44a2289b88c7e0a5'
        olen = {n+'.olean':v['compiled']['sha256'] for n,v in compiled.items() if v['compiled']}
        if success:
            olen['probe.olean'] = result['final_olean']['sha256']
        if olen:
            oa = next(x for x in artifacts if x['name'].startswith('w29-registration-modules-'))
            with NamedTemporaryFile() as fd:
                fetch_zip(oa, fd)
                with ZipFile(fd) as binary:
                    for path, h in olen.items():
                        with binary.open(path) as f:
                            got = sha256()
                            while chunk := f.read(1 << 20):got.update(chunk)
                        assert got.hexdigest() == h, path
        else:oa = None
        report = {'github_sha':result['github_sha'],'run_id':int(result['github_run_id']),'official_checked':False,'compiler_result':result['status'],'registered_family_composed':success,'kernel_final_declaration':root,'runtime':result.get('lean_version'),'compiler_seconds':invocation['elapsed_seconds'],'actual_axiom_reports':actual_reports,'checked_root_statement_blob':git_blob(target),'compiler_errors_by_file':dict(Counter(e.get('fileName','?') for e in errors)),'compiler_errors':errors,'module_results':markers,'original_source_sha256':originals,'binary_olean_sha256':olen,'artifacts':[{'id':a['id'],'name':a['name'],'digest':a['digest']} for a in [proof_artifact,oa] if a],'verified_receipt_members':len(checks),'receipt_payload_sha256':digest(payload)}
        (out/'registration-composition-verdict.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
        print(json.dumps({k:report[k] for k in ['run_id','github_sha','registered_family_composed','kernel_final_declaration','compiler_errors_by_file','actual_axiom_reports','verified_receipt_members','receipt_payload_sha256']},indent=2))
        return success

if __name__=='__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('artifacts', type=Path)
    p.add_argument('output', type=Path)
    p.add_argument('--registered-layout', required=True, type=Path)
    p.add_argument('--expected-commit', required=True)
    p.add_argument('--expected-run', required=True, type=int)
    args = p.parse_args()
    records = json.loads(args.artifacts.read_bytes())['artifacts']
    raise SystemExit(0 if validate(records, args.output, args.registered_layout, args.expected_commit, args.expected_run) else 1)
