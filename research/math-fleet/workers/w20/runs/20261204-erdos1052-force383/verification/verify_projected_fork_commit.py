"""Verify one saved fork commit response against a pinned tree, optionally using raw Git commit bytes."""

import argparse
import base64
from datetime import datetime
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import re

from check_submission_commit import REGISTERED_PROOF
from project_submission_tree import oid, project


HERE = Path(__file__).resolve().parent
BASE = '5094ee7df3ba013e6d9327ba4a75e1a0e41df8d6'
SNAPSHOT_SHA256 = '88834c98d5ca5a6e8a001ab618e8efac088d0c012ba3b54ce754291cd2ca10cb'
PROOFS = {
    'sync-clean-submission': '306ac29fcc17fefd63c8b83b0a807ff1d6b4d152b58b602373f0b41675393735',
    'sync-abbrev-submission': '7f15fb789fe713897efe6cf9533fe7684e1c26dacd120201ae76cea177a9a0be',
}


def raw_unsigned_commit(metadata, parents, head, extra_offsets=()):
    if metadata['verification']['reason'] != 'unsigned' or metadata['verification'].get('signature'):
        raise ValueError('To verify this commit, supply --raw-commit fork-commit.raw. Read the single commit from the public fork with:\n'
                         '  repo=$(mktemp -d)\n'
                         '  git init -q --bare "$repo"\n'
                         '  git -C "$repo" fetch -q --no-tags --depth=1 --filter=tree:0 '
                         f'https://github.com/tharunekam/open-math-agents.git {head}\n'
                         f'  git -C "$repo" cat-file commit {head} > fork-commit.raw')
    prefix = 'tree ' + metadata['tree']['sha'] + '\n' + ''.join('parent ' + p + '\n' for p in parents)
    lines = []
    offsets = list(extra_offsets)
    for role in ('author', 'committer'):
        identity = metadata[role]
        dt = datetime.fromisoformat(identity['date'])
        if dt.utcoffset() is None:
            raise ValueError('Commit identity timestamp has no timezone')
        offsets.append(dt.strftime('%z'))
        lines.append(f"{role} {identity['name']} <{identity['email']}> {int(dt.timestamp())} ")
    # GitHub normalizes identity dates to UTC. Recover the raw offset by checking
    # the supplied commit hash. Custom offsets can be included via --offset.
    offsets += ['-0600', '-0500', '+0000', '-0000']
    for minutes in range(-12 * 60, 14 * 60 + 1, 15):
        h, m = divmod(abs(minutes), 60)
        offsets.append(f"{'-' if minutes < 0 else '+'}{h:02d}{m:02d}")
    offsets = list(dict.fromkeys(offsets))
    if not all(re.fullmatch(r'[+-][0-9]{4}', offset) for offset in offsets):
        raise ValueError('Invalid raw timezone offset')
    for a, b in itertools.chain(zip(offsets, offsets), itertools.product(offsets, repeat=2)):
        headers = prefix + lines[0] + a + '\n' + lines[1] + b + '\n\n'
        for message in (metadata['message'], metadata['message'] + '\n'):
            raw = (headers + message).encode('utf-8')
            if oid('commit', raw) == head:
                return raw
    raise ValueError('Could not reproduce the immutable commit hash from the API fields')


def verify(packet, head, response, extra_offsets=(), raw_commit=None):
    if not re.fullmatch('[0-9a-f]{40}', head) or response['sha'] != head:
        raise ValueError('API response does not match the requested immutable head')
    metadata = response['commit'] if 'commit' in response else response
    parents = [p['sha'] for p in response['parents']]
    if parents != [BASE]:
        raise ValueError('Commit does not have exactly the pinned upstream parent')
    data = (HERE / 'publication-5094ee7d.json.gz').read_bytes()
    if hashlib.sha256(data).hexdigest() != SNAPSHOT_SHA256:
        raise ValueError('Pinned tree snapshot digest mismatch')
    snapshot = json.loads(gzip.decompress(data))
    projection = project(snapshot, (HERE / packet / 'proof.lean').read_bytes(), REGISTERED_PROOF, PROOFS[packet])
    if projection['parent'] != BASE or metadata['tree']['sha'] != projection['expected_tree']:
        raise ValueError('Commit tree differs from the checked single proof addition')
    raw = raw_unsigned_commit(metadata, parents, head, extra_offsets) if raw_commit is None else raw_commit
    if oid('commit', raw) != head:
        raise ValueError('Raw Git commit bytes do not match the proposed head SHA')
    header = raw.split(b'\n\n', 1)[0].splitlines()
    if header[:1] != [b'tree ' + projection['expected_tree'].encode()] or [line for line in header if line.startswith(b'parent ')] != [b'parent ' + BASE.encode()]:
        raise ValueError('Raw Git commit headers do not match the checked tree and single parent')
    verification = dict(base=BASE, head=head, tree=projection['expected_tree'], parents=parents,
                        path=REGISTERED_PROOF, bytes=projection['proof_bytes'], sha256=projection['sha256'],
                        git_blob=projection['git_blob'], mode=projection['mode'], changed_paths=1, external_access=False)
    return dict(status='PREPARED_COMMIT_PROVENANCE_VERIFIED', verification=verification,
                head=head, parents=parents, commit_object_base64=base64.b64encode(raw).decode('ascii'),
                snapshot_sha256=SNAPSHOT_SHA256, changed_paths=1, projection=projection)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet', choices=tuple(PROOFS), required=True)
    parser.add_argument('--head', required=True)
    parser.add_argument('--commit-json', type=Path, required=True)
    parser.add_argument('--offset', action='append', default=[], help='Extra raw timezone to try, e.g. --offset=+0540')
    parser.add_argument('--raw-commit', type=Path, help='Exact bytes from git cat-file commit HEAD, including any signature')
    args = parser.parse_args()
    raw = args.raw_commit.read_bytes() if args.raw_commit is not None else None
    print(json.dumps(verify(args.packet, args.head, json.loads(args.commit_json.read_bytes()), args.offset, raw), sort_keys=True))
