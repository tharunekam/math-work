"""Verify the phase-one publication commit offline from its canonical Git base."""
from pathlib import Path
import argparse,re
from clean_fork_check import build

BASE = 'ecd11c4acf562aceeae4a14a0a8af77ff66e0ecb'
HEAD = 'c59cbe1b5170a2d4cfdbdebbcd2b5991d538916b'
TREE = '957d280a4cd88630799563bcf27d8f92977b9552'
PACK = '6c9db999dcb55c9e7706ff0d51bbe96c11849009a20388d03f753a3494b0acaf'


def render():
    s = build('parent', BASE, HEAD)
    start = s.index('      - name: Read the immutable clean submission')
    end = s.index('      - name: Obtain the canonical checker', start)
    checkout = s[start:end].replace('Read the immutable clean submission','Check out the parent of the immutable submission')
    checkout = checkout.replace('repository: tharunekam/open-math-agents','repository: lefttosolve2/open-math-agents')
    checkout = checkout.replace('ref: ${{ env.FORK_HEAD }}','ref: ${{ env.CANONICAL }}')
    s = s[:start]+checkout+s[end:]
    s = s.replace('            research/lefttosolve/oeis-a271648/checker',
                  '            research/math-fleet/workers/w129/publication\n            research/lefttosolve/oeis-a271648/checker')
    k = '          test "$(git -C candidate rev-parse HEAD)" = "$FORK_HEAD"'
    block = f"""          pack=evidence/research/math-fleet/workers/w129/publication/phase1.pack
          printf '%s  %s\\n' {PACK} "$pack" | sha256sum --check
          test "$(git -C candidate rev-parse HEAD)" = "$CANONICAL"
          # Materialize the acknowledged thin-pack bases before running index-pack.
          git -C candidate cat-file -e "$CANONICAL^{{tree}}"
          git -C candidate cat-file -e "$CANONICAL:reductions"
          git -C candidate index-pack --stdin --fix-thin < "$pack"
          test "$(git -C candidate rev-parse "$FORK_HEAD^{{tree}}")" = {TREE}
          git -C candidate switch -c batch/w129-erdos107-h4-sign-split-ecd11c4a "$FORK_HEAD"
          printf '%s\\n' {TREE} > result/submission-tree.txt
          printf '%s\\n' {PACK} > result/submission-pack-sha256.txt
"""
    if s.count(k)!=1:raise ValueError('unexpected fork-bind template')
    return s.replace(k,block+k)


if __name__=='__main__':
    print(render(),end='')
