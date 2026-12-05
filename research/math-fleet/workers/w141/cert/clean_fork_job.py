"""Build the second stock-checker job for a verified, one-file W141 submission branch."""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGET = 'Erdos64.erdos_64.R4.H1.R1.H1.R1.H1'


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f'unexpected workflow template at {old!r}')
    return source.replace(old, new)


def make(canonical, fork, digest):
    for value, length in [(canonical, 40), (fork, 40), (digest, 64)]:
        if not re.fullmatch(rf'[0-9a-f]{{{length}}}', value):
            raise ValueError('expected an immutable hexadecimal Git or source digest')
    template = ROOT / 'official.yml'
    if not template.is_file():
        template = ROOT.parents[3] / '.github/workflows/w141-official.yml'
    source = template.read_text()
    source = replace_once(source, 'name: Official Lean check for W141 bounded C8 step',
                          'name: Check the W141 clean fork submission')
    source = replace_once(source, "      - '.github/workflows/w141-official.yml'\n"
                          f"      - 'research/math-fleet/workers/w141/proofs/{TARGET}.lean'",
                          "      - '.github/workflows/w141-clean-fork.yml'")
    source = replace_once(source, 'group: w141-c8-official', 'group: w141-c8-clean-fork')
    source = replace_once(source, 'CANONICAL: 91fb9c2dc8174c34f345dc48e8310df4a6f527dc',
                          f'CANONICAL: {canonical}\n      FORK_HEAD: {fork}\n      DIGEST: {digest}')
    source = replace_once(source, '            research/math-fleet/workers/w141/proofs\n', '')
    marker = '      - name: Obtain the canonical checker, catalogue and Erdős 64 ancestry'
    checkout = f"""      - name: Read the immutable clean fork commit
        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262
        with:
          repository: tharunekam/open-math-agents
          ref: ${{{{ env.FORK_HEAD }}}}
          fetch-depth: 2
          path: candidate
          persist-credentials: false
          sparse-checkout-cone-mode: false
          sparse-checkout: |
            /proofs/{TARGET}.lean
"""
    source = replace_once(source, marker, checkout+marker)
    source = replace_once(source, '          cp "evidence/research/math-fleet/workers/w141/$file" "canonical/$file"',
                          '''          test "$(git -C candidate rev-parse HEAD)" = "$FORK_HEAD"
          test "$(git -C candidate show -s --format=%P HEAD)" = "$CANONICAL"
          git -C candidate diff --name-status "$CANONICAL" HEAD > result/fork-diff.txt
          printf 'A\\t%s\\n' "$file" | diff -u - result/fork-diff.txt
          printf '%s  %s\\n' "$DIGEST" "candidate/$file" | sha256sum --check
          printf '%s\\n' "$FORK_HEAD" > result/fork-head.txt
          cp "candidate/$file" "canonical/$file"''')
    return replace_once(source, 'name: w141-official-', 'name: w141-clean-fork-')


def make_packed(record):
    """Restore the exact clean Git objects when the fork transport is unavailable."""
    base, head = record['base'], record['head']
    tree, pack = record['tree'], record['pack_sha256']
    if not re.fullmatch('[0-9a-f]{40}', tree) or not re.fullmatch('[0-9a-f]{64}', pack):
        raise ValueError('invalid pack or tree digest')
    source = make(base, head, record['proof_sha256'])
    source = replace_once(source,
        '            research/lefttosolve/oeis-a271648/checker',
        '            research/math-fleet/workers/w141/publication\n'
        '            research/lefttosolve/oeis-a271648/checker')
    source = replace_once(source,
        '          repository: tharunekam/open-math-agents\n          ref: ${{ env.FORK_HEAD }}',
        '          repository: lefttosolve2/open-math-agents\n          ref: ${{ env.CANONICAL }}')
    check_head = '          test "$(git -C candidate rev-parse HEAD)" = "$FORK_HEAD"'
    unpack = f"""          pack=evidence/research/math-fleet/workers/w141/publication/verified-source.pack
          printf '%s  %s\\n' {pack} "$pack" | sha256sum --check
          test "$(git -C candidate rev-parse HEAD)" = "$CANONICAL"
          git -C candidate cat-file -e "$CANONICAL^{{tree}}"
          git -C candidate cat-file -e "$CANONICAL:proofs"
          git -C candidate index-pack --stdin --fix-thin < "$pack"
          test "$(git -C candidate rev-parse "$FORK_HEAD^{{tree}}")" = {tree}
          git -C candidate switch -c w141-clean-submission "$FORK_HEAD"
          printf '%s\\n' {tree} > result/submission-tree.txt
          printf '%s\\n' {pack} > result/submission-pack-sha256.txt
"""
    return replace_once(source, check_head, unpack+check_head)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for param in ['canonical', 'fork_head', 'source_sha256']:
        p.add_argument(param)
    args = p.parse_args()
    print(make(args.canonical, args.fork_head, args.source_sha256), end='')
