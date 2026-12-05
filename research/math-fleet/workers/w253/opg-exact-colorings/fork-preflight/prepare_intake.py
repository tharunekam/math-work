"""Prepare this worker's publisher file entry from an actual clean-fork stock verdict."""

import argparse
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile

LEAF = 'opg-exact-colorings-of-graphs.R2.H1.R1.H1'
PROOF = 'proofs/' + LEAF + '.lean'
PARENT = 'reductions/opg-exact-colorings-of-graphs.R2.H1.R1.lean'
PARENT_BLOB = '32cb1c706f3a56bff32507b37aed4762defc0199'
WORKER = 'research/math-fleet/workers/w253/opg-exact-colorings/'
ARCHIVE = 'verification/oma-publication/'
FORMAL = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'


def accept(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def prepare(args):
    for label in ('worker_commit', 'base', 'fork_head'):
        accept(re.fullmatch(r'[0-9a-f]{40}', getattr(args, label)), 'invalid ' + label)
    accept(re.fullmatch(r'https://github\.com/tharunekam/math-work/actions/runs/[0-9]+'
                        r'(?:/job/[0-9]+)?', args.run_url), 'invalid run URL')
    proof = args.proof.read_bytes()
    digest = hashlib.sha256(proof).hexdigest()
    blob = hashlib.sha1(b'blob ' + str(len(proof)).encode() + b'\0' + proof).hexdigest()
    with ZipFile(args.artifact) as bundle:
        receipt = bundle.read('verdict.json')
        verdict = json.loads(receipt)
        accept(verdict['verdict'] == 'accepted' and verdict['ok'] and not verdict['errors'],
               'the stock checker has not accepted this source')
        accept(verdict['file'] == PROOF and verdict['theorem'] == 'OMA.solution'
               and verdict['prerequisite'] == PARENT
               and verdict['target'] == 'OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1.H1',
               'the stock verdict concerns another declaration or path')
        accept(bundle.read('check.exit').strip() == b'0', 'the clean check did not exit zero')
        accept(bundle.read('diff.tsv').decode().splitlines() == ['A\t' + PROOF],
               'the public fork diff is not a single proof addition')
        accept(bundle.read('proof.sha256').decode().strip().split() == [digest, PROOF],
               'the bytes differ from the clean checker input')
        identities = {'fork-head.sha': args.fork_head, 'base.sha': args.base,
                      'proof-blob.sha': blob, 'prerequisite-blob.sha': PARENT_BLOB}
        for name, expected in identities.items():
            accept(bundle.read(name).decode().strip() == expected, 'mismatched ' + name)
        setup = bundle.read('setup.log').decode().splitlines()
        accept('canonical ' + args.fork_head in setup and 'formal ' + FORMAL in setup,
               'clean run did not use the supplied fork head or pinned environment')
    source_path = WORKER + ('tight/' if args.variant == 'tight' else '') + PROOF
    entry = {'path': PROOF, 'kind': 'new exact proof', 'blob': blob, 'sha256': digest,
             'source': ARCHIVE + PROOF, 'source_branch': 'research/math-fleet/w253',
             'source_commit': args.worker_commit, 'source_path': source_path,
             'receipt': ARCHIVE + 'receipts/' + LEAF + '.json',
             'receipt_sha256': hashlib.sha256(receipt).hexdigest(),
             'checked_against': args.base, 'checker_run': args.run_url, 'author_worker': 'w253',
             'prerequisite_path': PARENT, 'prerequisite_blob': PARENT_BLOB,
             'clean_fork': 'tharunekam/open-math-agents',
             'clean_branch': 'batch/w253-erickson-boundary', 'clean_commit': args.fork_head,
             'clean_checked_against': args.base, 'formal_commit': FORMAL}
    outputs = {entry['source']: proof, entry['receipt']: receipt,
               'manifest-entry.json': (json.dumps(entry, indent=2) + '\n').encode()}
    if args.ready:
        registry = json.loads(args.ready.read_bytes())
        accept(all(item['path'] != PROOF for item in registry['files']),
               'this proof already has a publisher entry')
        registry['files'].append(entry)
        outputs[ARCHIVE + 'ready.json'] = (json.dumps(registry, indent=2) + '\n').encode()
    for name, data in outputs.items():
        dest = args.output / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    return entry


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('proof', type=Path)
    parser.add_argument('artifact', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--variant', required=True, choices=['tight', 'broad'])
    for name in ('worker-commit', 'base', 'fork-head', 'run-url'):
        parser.add_argument('--' + name, required=True)
    parser.add_argument('--ready', type=Path, help='current main publisher registry')
    print(json.dumps(prepare(parser.parse_args()), indent=2))
