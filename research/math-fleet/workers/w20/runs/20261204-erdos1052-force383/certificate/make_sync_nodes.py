"""Produce the alternative single-file source by synchronizing elaboration of forest nodes."""

import argparse
import hashlib
import json
from pathlib import Path
import re


BASE_SHA256 = '544367fa520bcea713da7d4be6ce6c1dba28d90dc7aecd70f93e1fe1f06e9ce1'
NODES = re.compile(rb'^private theorem (h([ab])\d+ : Safe [ab]\d+ := verifySplit )', re.MULTILINE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('base', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    data = args.base.read_bytes()
    if hashlib.sha256(data).hexdigest() != BASE_SHA256:
        parser.error('input does not match the clean submission proof')
    nodes = list(NODES.finditer(data))
    if len(nodes) != 579:
        parser.error('unexpected generated node family')
    alternative = NODES.sub(rb'private def \1', data)
    with args.output.open('xb') as stream:
        stream.write(alternative)
    print(json.dumps({'input_sha256': BASE_SHA256, 'output_sha256': hashlib.sha256(alternative).hexdigest(),
                      'output_bytes': len(alternative), 'private_node_helpers_changed': len(nodes),
                      'official_gate_status': 'UNVERIFIED'}, sort_keys=True))


if __name__ == '__main__':
    main()
