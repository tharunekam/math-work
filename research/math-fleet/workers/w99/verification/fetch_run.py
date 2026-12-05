"""Fetch public W99 official-check artifacts and verify their published digests."""
import argparse
import hashlib
from html.parser import HTMLParser
import io
import json
from pathlib import Path
import re
import time
from urllib.request import Request, urlopen
from zipfile import ZipFile


class Artifacts(HTMLParser):
    def __init__(self):
        super().__init__()
        self.rows = []
        self.row = None

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == 'tr' and 'data-artifact-id' in attrs:
            self.row = [attrs['data-artifact-id'], []]

    def handle_data(self, data):
        if self.row:
            self.row[1].append(data.strip())

    def handle_endtag(self, tag):
        if tag == 'tr' and self.row:
            self.rows.append((self.row[0], ' '.join(self.row[1])))
            self.row = None


def retrieve(url):
    request = Request(url, headers={'User-Agent': 'math-fleet-verification'})
    with urlopen(request, timeout=40) as response:
        return response.read()


def fetch(run, commit, output):
    url = f'https://github.com/tharunekam/math-work/actions/runs/{run}'
    parser = Artifacts()
    parser.feed(retrieve(url).decode())
    done = []
    for artifact_id, text in parser.rows:
        name = re.search(r'w99-((?:clean-)?(?:exponent-seven|next-prime-13|six-budget-47(?:-after43)?|six-budget-43-(?:other|with61|with103)))-' + re.escape(commit) + r'-(\d+)', text)
        sha = re.search(r'sha256:([0-9a-f]{64})', text)
        if not name or not sha:
            continue
        stem = name[1]
        directory = output / str(run) / stem
        directory.mkdir(parents=True, exist_ok=True)
        archive = directory / 'receipt.zip'
        expected = sha[1]
        raw = archive.read_bytes() if archive.exists() else b''
        if hashlib.sha256(raw).hexdigest() != expected:
            raw = retrieve(f'https://nightly.link/tharunekam/math-work/actions/artifacts/{artifact_id}.zip')
        if hashlib.sha256(raw).hexdigest() != expected:
            raise ValueError('GitHub artifact digest mismatch')
        with ZipFile(io.BytesIO(raw)) as z:
            listed = set(z.namelist())
            if 'evidence-commit' in listed and z.read('evidence-commit').decode().strip() != commit:
                raise ValueError('Research commit mismatch')
            for member in ('verdict.json', 'exit', 'stderr', 'stdout', 'input.sha256', 'compiler.jsonl',
                           'lean-version', 'canonical-commit', 'formal-commit', 'evidence-commit',
                           'clean-submission-commit', 'clean-submission-tree', 'lint.json'):
                if member in listed:
                    (directory / member).write_bytes(z.read(member))
            errors = []
            if 'compiler.jsonl' in listed:
                for line in z.read('compiler.jsonl').decode(errors='replace').splitlines():
                    try:
                        msg = json.loads(line)
                    except ValueError:
                        continue
                    if msg.get('severity') == 'error':
                        errors.append({'position':msg.get('pos'), 'message':msg.get('data')})
            (directory / 'errors.json').write_text(json.dumps(errors, indent=2)+'\n')
        archive.write_bytes(raw)
        receipt = {'url':url, 'artifact_id':artifact_id, 'sha256':expected, 'research_commit':commit}
        (directory / 'artifact.json').write_text(json.dumps(receipt, indent=2)+'\n')
        verdict = directory / 'verdict.json'
        state = json.loads(verdict.read_text()).get('verdict') if verdict.exists() else 'setup_incomplete'
        done.append((stem,state,len(errors)))
    return done


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('run',type=int)
    p.add_argument('commit')
    p.add_argument('output',type=Path)
    p.add_argument('--expect',type=int,default=2)
    p.add_argument('--wait',action='store_true')
    args = p.parse_args()
    until = time.monotonic()+7200
    previous = None
    while True:
        try:
            observed = fetch(args.run,args.commit,args.output)
            if observed != previous:
                print(observed,flush=True)
                previous = observed
            if len(observed) >= args.expect:
                break
        except (OSError,ValueError) as error:
            if not args.wait:
                raise
            print(str(error)[:180],flush=True)
        if not args.wait or time.monotonic() >= until:
            break
        time.sleep(45)
