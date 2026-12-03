#!/usr/bin/env bash
# Run from the saved w03 packet as its designated publisher. Writes one fork ref and one batch PR.
set -euo pipefail
packet=$(cd -- "$(dirname -- "$0")" && pwd)
target=arxiv-1810.06660.R2.H1.R1.H2.R2.H1
proof="proofs/$target.lean"
owner=tharunekam
repo=lefttosolve2/open-math-agents
branch=oma/batch-20261203-0742-w03-regular-coloring
blob=f4634d98c1ca70c1bcef960c9d8a8cc34bf70e0b
checked_head=1763e916a6f0d7aacf421a2910b292415802612e
checked_base=a863f1f4d19cd28d108a7c9d19934c556da2caff
title='[batch] Edge-color complements of perfect matchings'
stop() { printf '%s\n' "$*" >&2; exit 1; }

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

# These receipts were produced by the unmodified hosted checker on the clean one-file commit.
python3 -I - "$packet" "$proof" "$blob" > "$scratch/checked-inputs.tsv" <<'PY'
import hashlib, json, pathlib, re, sys
packet, path, blob = pathlib.Path(sys.argv[1]), sys.argv[2], sys.argv[3]
head = '1763e916a6f0d7aacf421a2910b292415802612e'
digest = '19b58353865812b97aa4b06943b466c5e4b74fec00b3732b98870a60809a10f5'
def require(test, message):
    if not test:
        raise SystemExit(message)
try:
    receipt_raw = (packet/'hosted-ci-47068090280/receipt.json').read_bytes()
    require(hashlib.sha256(receipt_raw).hexdigest() == '5e5e7c44bf2c49aad83d6d5880bb199c5926e82d3a42242de89ffcedb0b2d963', 'Hosted receipt digest differs.')
    receipt = json.loads(receipt_raw)
    raw = (packet/'hosted-ci-47068090280/verdict.json').read_bytes()
    verdict = json.loads(raw)
    proof = (packet/path).read_bytes()
    body = (packet/'PR_BODY.md').read_text()
    candidate = receipt['candidate']
    inputs_raw = (packet/'hosted-ci-47068090280/inputs.json').read_bytes()
    inputs = json.loads(inputs_raw)
    require(hashlib.sha256(inputs_raw).hexdigest() == receipt['inputs_sha256'] and
            inputs['local_candidate'] == candidate, 'Input manifest does not match the receipt.')
    entries = {entry['path']: entry for entry in inputs['bound_canonical_inputs']}
    file_names = ('tools/check.sh tools/lint.py tools/large_proofs.txt tools/oma_audit.lean '
                  'tools/oma_stage.lean tools/proof_checkout.py data/catalog.json data/extra.json '
                  'data/extra2.json data/extra3.json.gz data/placeholders.json').split()
    prereqs = {
        'statements/arxiv-1810.06660.lean': '1b92d4290264cc21b07cf4c5379ff3ece46e3b91',
        'reductions/arxiv-1810.06660.R2.lean': 'e638e6b20bdf9e9e563fd26f08dc4c517a97bae7',
        'reductions/arxiv-1810.06660.R2.H1.R1.lean': 'de916552bcf146e5a3bf16ad046a2c35c9700b23',
        'reductions/arxiv-1810.06660.R2.H1.R1.H2.R2.lean': 'e4e4172499e11ede38483b2649065dd890c3f035',
    }
    require(set(file_names) <= entries.keys() and
            all(entries[k]['blob'] == h for k, h in prereqs.items()), 'Incomplete checker or prerequisite input set.')
    for name, entry in entries.items():
        require(re.fullmatch(r'(?:tools|data|statements|reductions)/[A-Za-z0-9._/-]+', name) and
                '..' not in pathlib.PurePath(name).parts and re.fullmatch('[0-9a-f]{40}', entry['blob']) and
                entry['matches_git_bytes'] is True, 'Invalid bound input.')
        print(entry['blob'], name)
    require(receipt['checker_exit'] == receipt['harness_exit'] == 0 and
            verdict == receipt['official_verdict'] and verdict['verdict'] == 'accepted' and
            verdict['ok'] is True and verdict['file'] == path and not verdict['errors'],
            'An accepted official receipt for this exact proof is required.')
    require(candidate['head'] == head and candidate['proof']['path'] == path and
            candidate['proof']['blob'] == blob and candidate['proof']['sha256'] == digest and
            hashlib.sha256(proof).hexdigest() == digest and
            receipt['raw_sha256']['verdict.json'] == hashlib.sha256(raw).hexdigest(),
            'The checked head, proof, or verdict digest differs from the preserved packet.')
    report = re.search(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", verdict['log'])
    require(report and set(map(str.strip, report[1].split(','))) <= {'propext','Classical.choice','Quot.sound'},
            'Missing or unexpected axiom audit.')
    require(head in body and digest in body and 'pending' not in body.lower(),
            'Finalize PR_BODY.md with the checked head and digest before submission.')
except (OSError, KeyError, ValueError) as error:
    raise SystemExit(f'Incomplete publisher packet: {error}')
PY
export GH_HOST=github.com
[[ $(gh api /user --jq .login) == "$owner" ]] || stop "Authenticate gh as $owner."
export GIT_TERMINAL_PROMPT=0
git init --quiet "$scratch"
cd "$scratch"
git remote add upstream "https://github.com/$repo.git"
git remote add fork "https://github.com/$owner/open-math-agents.git"
git config --local --add 'credential.https://github.com.helper' ''
git config --local --add 'credential.https://github.com.helper' '!gh auth git-credential'

# Update a local publication receipt only from observed remote state.
record_result() {
  python3 -I - "$packet" "$target" "$branch" "$@" <<'PY'
import datetime, json, os, pathlib, tempfile, sys
packet = pathlib.Path(sys.argv[1])
target, branch, stage, head, base, url, merged = sys.argv[2:]
checked = json.loads((packet/'hosted-ci-47068090280/receipt.json').read_text())['candidate']
result = {'target': target, 'observed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'fork': 'tharunekam/open-math-agents', 'branch': branch, 'stage': stage,
          'published_head': head, 'published_base': base, 'checked_source_head': checked['head'],
          'checked_source_base': checked['base'], 'proof': checked['proof']['path'],
          'proof_blob': checked['proof']['blob'], 'proof_sha256': checked['proof']['sha256'],
          'official_checker_ran_on_published_head': head == checked['head'],
          'checker_run': 'https://github.com/tharunekam/math-work/actions/runs/47068090280',
          'upstream_pr': url or None, 'upstream_merged_at': None if merged == 'unmerged' else merged}
with tempfile.NamedTemporaryFile('w', dir=packet, delete=False) as output:
    json.dump(result, output, indent=2)
    output.write('\n')
os.replace(output.name, packet/'PUBLISH_RESULT.json')
PY
}
# A prior ambiguous creation may already have succeeded. Verify its actual changed file.
reconcile_pr() {
  local rows number state merged tip url changes parent
  rows=$(gh api --method GET "repos/$repo/pulls" -f state=all -f base=main -f head="$owner:$branch" \
    --jq '.[] | [.number,.state,(.merged_at // "unmerged"),.head.sha,.html_url] | @tsv') || stop 'Exact PR lookup failed.'
  [[ -n $rows ]] || return 0
  while IFS=$'\t' read -r number state merged tip url; do
    changes=$(gh api --paginate "repos/$repo/pulls/$number/files" --jq '.[] | [.status,.filename,.sha] | @tsv') || stop 'PR file readback failed.'
    [[ $changes == $'added\t'"$proof"$'\t'"$blob" ]] || stop "Different content on the named PR: $url"
    if [[ $state == open || $merged != unmerged ]]; then
      parent=$(gh api "repos/$repo/git/commits/$tip" --jq '.parents | map(.sha) | join(" ")') || stop 'Exact published parent lookup failed.'
      [[ $parent =~ ^[a-f0-9]{40}$ ]] || stop 'The existing PR head is not a single-parent submission.'
      if [[ $merged == unmerged ]]; then
        record_result pr_open "$tip" "$parent" "$url" "$merged"
      else
        record_result pr_merged "$tip" "$parent" "$url" "$merged"
      fi
      printf 'Existing PR %s, state %s, merge time %s, head %s\n' "$url" "$state" "$merged" "$tip"
      exit 0
    fi
  done <<< "$rows"
  stop 'This exact submission branch has a closed, unmerged PR. Reconcile its verdict before retrying.'
}
fork_tip() { git ls-remote --heads fork "refs/heads/$branch" | cut -f1; }
reconcile_pr
prior=$(fork_tip)
# This competing batch was verified separately even before the text search indexed it.
prior_state=$(gh api "repos/$repo/pulls/186452" --jq .state) || stop 'Cannot reconcile the known competing PR #186452.'
if [[ $prior_state == open ]]; then
  prior_files=$(gh api --paginate "repos/$repo/pulls/186452/files" --jq '.[] | select(.status != "removed") | .filename') || stop 'Cannot verify files of #186452.'
  if grep -Fxq "$proof" <<< "$prior_files"; then
    stop "Publication on hold: https://github.com/$repo/pull/186452 already contains this exact target."
  fi
fi
git fetch --quiet --filter=blob:none --depth=2 --no-tags upstream refs/heads/main
base=$(git rev-parse FETCH_HEAD)
if [[ -n $(git ls-tree "$base" -- "$proof") ]]; then
  stop "Canonical main $base already contains $proof."
fi
verify_dependencies() {
  local rev=$1 expected file
  while read -r expected file; do
    [[ $(git rev-parse "$rev:$file") == "$expected" ]] || stop "Canonical checker input changed: $file. Run a fresh official check and update its binding."
  done < "$scratch/checked-inputs.tsv"
}
verify_dependencies "$base"
# The upstream client treats an unreachable filing-order index as advisory. Also inspect indexed PR files.
if curl --fail --silent --show-error --max-time 12 --get 'https://lefttosolve.com/api/pending' \
    --data-urlencode view=earliest --data-urlencode "paths=$proof" --data-urlencode "by=$owner" -o order.json; then
  python3 -I - "$proof" "$target" <<'PY'
import json, sys
try:
    matches = json.load(open('order.json'))['earliest']
    if not isinstance(matches, dict): raise ValueError('unreadable earliest map')
    if any(key in matches for key in sys.argv[1:]): raise SystemExit(f'Earlier filing: {matches}')
except (KeyError, ValueError, OSError) as error:
    print(f'Filing-order index unavailable: {error}', file=sys.stderr)
PY
else
  printf 'Filing-order index unavailable. Checking GitHub PRs.\n' >&2
fi
numbers=$(gh api --paginate --method GET search/issues -f "q=repo:$repo is:pr is:open \"$target\"" -f per_page=100 --jq '.items[].number')
for number in $numbers; do
  paths=$(gh api --paginate "repos/$repo/pulls/$number/files" --jq '.[] | select(.status != "removed") | .filename')
  if grep -Fxq "$proof" <<< "$paths"; then stop "Existing proof in https://github.com/$repo/pull/$number"; fi
done

head=
diff_base=$base
canonical_ancestor() {
  local status
  [[ $1 == "$base" ]] && return 0
  status=$(gh api "repos/$repo/compare/$1...$base" --jq .status) || stop 'Canonical ancestry lookup failed.'
  [[ $status == ahead || $status == identical ]]
}
if [[ -n $prior && $prior != "$base" ]]; then
  git fetch --quiet --filter=blob:none --depth=2 --no-tags fork "refs/heads/$branch"
  [[ $(git rev-parse FETCH_HEAD) == "$prior" ]] || stop 'Fork ref changed during reconciliation.'
  if [[ -n $(git ls-tree "$prior" -- "$proof") ]]; then
    head=$prior
    diff_base=$(git rev-parse "$head^")
    canonical_ancestor "$diff_base" || stop 'Existing proof branch has a noncanonical parent.'
    verify_dependencies "$diff_base"
  else
    canonical_ancestor "$prior" || stop 'Existing ref contains unrecognized work.'
  fi
fi
if [[ -z $head ]]; then
  git read-tree "$base"
  [[ $(git hash-object -w "$packet/$proof") == "$blob" ]] || stop 'Proof blob mismatch.'
  git update-index --add --cacheinfo "100644,$blob,$proof"
  tree=$(git write-tree)
  if [[ $base == "$checked_base" ]]; then
    # Exact bytes of the original checked commit, including its original timestamp.
    head=$(git hash-object -w -t commit --stdin <<'CHECKED_COMMIT'
tree 7b682ba9c932cf42a5a3443894b9f8e87feadd94
parent a863f1f4d19cd28d108a7c9d19934c556da2caff
author Tharun <87104995+tharunekam@users.noreply.github.com> 1796283626 -0500
committer Tharun <87104995+tharunekam@users.noreply.github.com> 1796283626 -0500

Prove edge colorability for regular graphs on k + 2 vertices
CHECKED_COMMIT
)
    [[ $head == "$checked_head" && $(git rev-parse "$head^{tree}") == "$tree" ]] || stop 'Checked Git commit reconstruction failed.'
  else
    head=$(git -c user.name=Tharun -c user.email=87104995+tharunekam@users.noreply.github.com commit-tree "$tree" -p "$base" -m "Prove $target")
  fi
fi
[[ $(git diff-tree --no-commit-id --name-status -r "$diff_base" "$head") == $'A\t'"$proof" && $(git rev-parse "$head:$proof") == "$blob" ]] || stop 'Unexpected batch diff.'
if [[ $prior != "$head" ]]; then
  if ! git push fork "$head:refs/heads/$branch"; then
    reconcile_pr
    [[ $(fork_tip) == "$head" ]] || stop 'Push was unconfirmed. Inspect the exact fork ref before retrying.'
  fi
fi
[[ $(fork_tip) == "$head" ]] || stop 'Fork ref does not match the checked batch tree.'
record_result fork_pushed "$head" "$diff_base" '' unmerged
reconcile_pr
cp "$packet/PR_BODY.md" "$scratch/PR_BODY.md"
printf '\nThe published head is `%s` with parent `%s`. The GitHub-hosted checker ran on `%s`. Both heads contain proof blob `%s`.\n' \
  "$head" "$diff_base" "$checked_head" "$blob" >> "$scratch/PR_BODY.md"
gh pr create --repo "$repo" --base main --head "$owner:$branch" --title "$title" --body-file "$scratch/PR_BODY.md" || {
  reconcile_pr
  stop 'PR creation was unconfirmed. The fork ref is preserved.'
}
reconcile_pr
stop 'GitHub returned from PR creation without a matching PR readback.'
