"""Run one of four disjoint original native19 #1273 successor ranges on W102."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from urllib.error import HTTPError
from urllib.parse import quote
from urllib.request import Request, urlopen


REPO = 'tharunekam/math-work'
BRANCH = 'research/math-fleet/w102'
ROOT = 'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/root-860821/native-1426'
SOURCE = '4a5076c8f8844a632429203f7260bfa6b6323d2b'
PARENT = 'e63a7a5538476ff26ee61282f778e3430b29aed4'
ROOT_DATA = 'e6e0445e376f86fb31e50ce8c4de4deebdd6f41f'


def call(path, *, method='GET', data=None, raw=False, missing=False):
    headers = {'Authorization': 'Bearer ' + os.environ['GH_TOKEN'],
               'Accept': 'application/vnd.github.raw+json' if raw else 'application/vnd.github+json',
               'X-GitHub-Api-Version': '2022-11-28', 'User-Agent': 'w102-native-1426'}
    for attempt in range(6):
        try:
            request = Request('https://api.github.com/repos/' + REPO + path,
                              headers=headers, method=method, data=data)
            with urlopen(request, timeout=35) as response:
                body = response.read()
            return body if raw else json.loads(body)
        except HTTPError as err:
            if err.code == 404 and missing:
                return None
            if err.code not in (409, 422, 429, 500, 502, 503, 504) or attempt == 5:
                raise
            time.sleep(min(20, 2 ** attempt))


def path_url(path):
    return '/contents/' + quote(path, safe='/')


def fetch(path, pin, *, missing=False):
    return call(path_url(path) + '?ref=' + quote(pin, safe=''), raw=True, missing=missing)


def persist(path, body, row):
    previous = fetch(path, BRANCH, missing=True)
    if previous is not None:
        if previous != body:
            raise RuntimeError('divergent preexisting scoped result ' + path)
        return
    payload = {'message': 'MO-460505 W102 certify 1426 / 19#1273 / 21#' + str(row),
               'content': base64.b64encode(body).decode(), 'branch': BRANCH}
    try:
        response = call(path_url(path), method='PUT', data=json.dumps(payload).encode())
    except HTTPError:
        if fetch(path, BRANCH, missing=True) == body:
            return
        raise
    if fetch(path, response['commit']['sha']) != body:
        raise RuntimeError('immutable readback failed')


def main():
    if os.environ['GITHUB_REPOSITORY'] != REPO or os.environ['GITHUB_REF_NAME'] != BRANCH:
        raise RuntimeError('wrong repository or branch')
    lane = int(sys.argv[1])
    if lane not in range(4):
        raise ValueError('invalid lane')
    request = json.loads(Path(ROOT, 'hosted-1273/request.json').read_text())
    if request['projection'] != PARENT or request['solver'] != SOURCE or request['root'] != ROOT_DATA:
        raise RuntimeError('wrong request inputs')
    parent = json.loads(fetch(ROOT + '/mandatory-projections/native19-1273.json', PARENT))
    ids = parent['ids']
    if parent['m'] != 21 or parent['selected'] != [[19, 1273]] or len(ids) != 38 or ids != sorted(set(ids)):
        raise RuntimeError('invalid immutable parent catalogue')
    if request['original_native21_ids'] != ids:
        raise RuntimeError('request disagrees with complete physical parent')
    raw_source = fetch(ROOT + '/project-native1426.mjs', SOURCE)
    if hashlib.sha256(raw_source).hexdigest() != request['solver_sha256']:
        raise RuntimeError('solver digest mismatch')
    # Only data loading is adapted. The finite physical engine is left byte-for-byte intact.
    old = "const loadGit=(pin,p)=>JSON.parse(execFileSync('git',['show',pin+':'+p],{maxBuffer:24<<20,encoding:'utf8'}));"
    new = "const loadGit=(pin,p)=>JSON.parse(readFileSync(path.join(process.env.W102_INPUT_DIR,hash(pin+':'+p)),'utf8'));"
    source = raw_source.decode()
    if source.count(old) != 1:
        raise RuntimeError('unexpected solver I/O interface')
    pins = json.loads(source.split('const pins=', 1)[1].split(';\n', 1)[0])
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        def cache(pin, path):
            if len(pin) != 40 or not all(c in '0123456789abcdef' for c in pin):
                raise ValueError('source not fixed')
            body = fetch(path, pin)
            (tmp / hashlib.sha256((pin + ':' + path).encode()).hexdigest()).write_bytes(body)
            return body
        classes = None
        for name, (pin, p) in pins.items():
            body = cache(pin, p)
            if name == 'classes':
                classes = json.loads(body)
        for part in classes['shards']:
            cache(part['commit'], str(Path(pins['classes'][1]).parent / part['file']))
        script = tmp / 'project-native1426.mjs'
        script.write_text(source.replace(old, new))
        for ordinal, row in enumerate(ids):
            if ordinal % 4 != lane:
                continue
            target = ROOT + '/hosted-1273/rows/native21-' + str(row) + '.json'
            expected = [[19, 1273], [21, row]]
            def validate(result):
                if result['selected'] != expected or result['result']['selected'] != [[7, 1426]] + expected:
                    raise ValueError('result belongs to a different set of marked planes')
                if 'm' in result:
                    proof = result['physical']
                    if proof['mark'] != result['m'] or proof['open'] != result['ids']:
                        raise ValueError('missing mandatory-domain evidence')
                elif not result['result'].get('verdict'):
                    raise ValueError('missing direct closure outcome')
            previous = fetch(target, BRANCH, missing=True)
            if previous is not None:
                prior = json.loads(previous)
                if prior['solver'] != SOURCE or prior['parent'] != PARENT:
                    raise ValueError('incompatible prior result')
                validate(prior['research'])
                print('reused', ordinal, row, flush=True)
                continue
            output = tmp / (str(row) + '.json')
            subprocess.run(['node', str(script), str(output), '19:1273', '21:'+str(row)],
                           check=True, env={'PATH': os.environ['PATH'], 'W102_INPUT_DIR': str(tmp)}, timeout=900)
            result = json.loads(output.read_bytes())
            validate(result)
            receipt = {'solver': SOURCE, 'parent': PARENT, 'ordinal_in_parent': ordinal,
                       'native7':1426, 'research':result}
            persist(target, (json.dumps(receipt, separators=(',', ':'))+'\n').encode(), row)
            print('saved', ordinal, row, result['result']['verdict'], flush=True)


if __name__ == '__main__':
    main()
