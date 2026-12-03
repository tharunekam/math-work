"""Replay one saved merger queue with the proposed source, entirely offline."""

import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
REFERENCE = ROOT / "reference"
CANDIDATE = ROOT / "candidate" / "tools"
QUEUE_SHA = "78d92152df65ef7cb8bf6b9535ff6c90e18f621647e3d330d8ae8bee6ba85bf9"
PROVIDER = ROOT / "ORIGINAL-RUN.json"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def source_function(source, name):
    match = re.search(r"^" + re.escape(name) + r"\(\) \{[^\n]*\n.*?^\}\n", source, re.M | re.S)
    if match is None:
        raise ValueError(f"function missing from reviewed source: {name}")
    return match[0]


def run_bash(code, env, cwd):
    result = subprocess.run(["bash", "-c", code], cwd=cwd, env=env, capture_output=True)
    if result.returncode:
        raise ValueError(result.stderr.decode()[-3500:] or f"bash exited {result.returncode}")
    return result.stdout


def named_functions(source, names):
    return "\n".join(source_function(source, name) for name in names)


def write_patch(before, after, path):
    return "".join(difflib.unified_diff(
        before.splitlines(keepends=True), after.splitlines(keepends=True),
        fromfile="a/" + path, tofile="b/" + path,
    ))


def check_checkpoint_storage(tmp, base_env, old_loop, loop, queue, repaired, original_row):
    """Exercise both checkpoint formats against a temporary, file-protocol-only Git remote."""
    origin = tmp / "checkpoint.git"

    def git(*args):
        return subprocess.run(["git", *map(str,args)], env=base_env, capture_output=True, check=True).stdout

    git("init", "--bare", "--quiet", origin)

    def setup(name):
        root = tmp / name
        root.mkdir()
        for sub in ("done", "remerge", "review-rows"):
            (root/sub).mkdir()
        for fname in ("queue.tsv", "credit-retry", "quarantined-rows.tsv", "vlog.txt", "merger_out.txt"):
            (root/fname).touch()
        git("init", "--quiet", root/"base")
        git("-C", root/"base", "remote", "add", "origin", origin)
        tools = root/"base/tools"
        tools.mkdir()
        # The checkpoint's credit snapshot is an opaque unchanged dependency in this test.
        (tools/"credit_retries.py").write_text(
            "import os,pathlib,sys\nassert sys.argv[1:] == ['snapshot']\n"
            "sys.stdout.buffer.write(pathlib.Path(os.environ['CREDIT_RETRY_FILE']).read_bytes())\n"
        )
        return root

    def operate(root, source, action):
        env = dict(base_env, ROOT=str(root), ORDER_ROWS=str(root/"review-rows"),
                   CREDIT_RETRY_FILE=str(root/"credit-retry"))
        text = "iso() { date -u -d \"@$1\" +%FT%TZ; }\n" + source_function(source, action) + "\n" + action
        run_bash(text, env, root)

    def saved(path):
        return git("--git-dir", origin, "show", "refs/heads/merger-state:"+path)

    def survivors(root):
        return {
            "done": sorted(p.name for p in (root/"done").iterdir()),
            "remerge": {p.name:p.read_bytes() for p in (root/"remerge").iterdir()},
            "rejected": (root/"rejected.txt").read_bytes(),
            "credit": (root/"credit-retry").read_bytes(),
            "cursor": (root/"writer-receipt.cursor").read_bytes(),
        }

    legacy = setup("legacy")
    (legacy/"queue.tsv").write_bytes(queue)
    (legacy/"done"/"pr.99.example").touch()
    (legacy/"remerge"/"91").write_bytes(b"2\n")
    (legacy/"rejected.txt").write_bytes(b"92\n")
    (legacy/"credit-retry").write_bytes(b"opaque credit retry payload\n")
    (legacy/"writer-receipt.cursor").write_bytes(b"opaque writer cursor\n")
    controls = survivors(legacy)
    operate(legacy, old_loop, "state_save")
    assert b"quarantined-rows.tsv" not in git("--git-dir", origin, "ls-tree", "--name-only", "refs/heads/merger-state").splitlines()
    current = setup("current")
    operate(current, loop, "state_load")
    assert survivors(current) == controls
    assert (current/"queue.tsv").read_bytes() == queue
    assert (current/"quarantined-rows.tsv").read_bytes() == b""
    (current/"queue.tsv").write_bytes(repaired)
    (current/"quarantined-rows.tsv").write_bytes(original_row)
    operate(current, loop, "state_save")
    assert saved("quarantined-rows.tsv") == original_row and saved("queue.tsv") == repaired
    recovered = setup("cold")
    operate(recovered, loop, "state_load")
    assert (recovered/"queue.tsv").read_bytes() == repaired
    assert (recovered/"quarantined-rows.tsv").read_bytes() == original_row
    assert survivors(recovered) == controls


def main():
    registered = json.loads(PROVIDER.read_bytes())
    queue = (REFERENCE / "queue.tsv").read_bytes()
    assert sha(queue) == QUEUE_SHA
    lines = queue.splitlines(keepends=True)
    assert len(lines) == 1065 and all(x.endswith(b"\n") for x in lines)
    invalid = [i for i, row in enumerate(lines) if not re.fullmatch(
        rb"[A-Za-z0-9][A-Za-z0-9_.-]{0,249}", b".".join((row.split(b"\t")[0], row.split(b"\t")[2]))
    )]
    assert invalid == [0]
    old_id, remainder = lines[0].split(b"\t", 1)
    run_id = str(registered["id"]).encode()
    assert old_id.endswith(run_id)
    garbage = old_id[:-len(run_id)].decode()
    responses = []
    while garbage:
        record, end = json.JSONDecoder().raw_decode(garbage)
        responses.append(record)
        garbage = garbage[end:]
    assert len(responses) == 12 and all(r == responses[0] for r in responses)
    assert responses[0]["status"] == "404" and responses[0]["message"] == "Not Found"
    normalized = run_id + b"\t" + remainder
    registered_row = "\t".join(str(registered[k]) for k in [
        "id", "head_sha", "run_attempt", "html_url", "updated_at", "conclusion", "display_title",
    ]).encode()
    assert normalized.rstrip(b"\n") in (registered_row, registered_row + b"\t")
    assert registered["repository"]["full_name"] == "tharunekam/open-math-agents"
    assert (registered["event"], registered["path"], registered["status"]) == (
        "pull_request", ".github/workflows/check-proof.yml", "completed",
    )
    repaired = normalized + b"".join(lines[1:])
    loop = (CANDIDATE / "merger_loop.sh").read_text()
    order = (CANDIDATE / "merger_order.sh").read_text()
    old_loop = (REFERENCE / "merger_loop.sh").read_text()
    old_order = (REFERENCE / "merger_order.sh").read_text()
    for name in ("merger_loop.sh", "merger_order.sh"):
        subprocess.run(["bash", "-n", str(CANDIDATE / name)], check=True)
    assert loop.index('normalize_merger_queue_file "$ROOT/queue.tsv" ||') < loop.index("pending_poll & PNPID")
    assert loop.index('normalize_merger_queue_file "$SPOOL_FILE" ||') < loop.index("xargs -r awk '1' < spool.list")
    functions = named_functions(loop, [
        "emit_finished_run", "archive_invalid_row", "recover_finished_row", "normalize_merger_queue_file",
    ])
    checkkey = source_function(order, "valid_merger_key")
    previous_reserve = source_function(old_order, "reserve_merger_turn")
    mock = r'''
gh() {
  [[ $1 == api && $2 == repos/tharunekam/open-math-agents/actions/runs/46349729667 && $3 == --jq ]] || return 13
  case "${MOCK:-good}" in
    error) printf '%s' "$ERROR_BYTES"; return 1 ;;
    wronghead) jq '.head_sha = "0000000000000000000000000000000000000000"' "$PROVIDER" | jq -r "$4" ;;
    wrongworkflow) jq '.path = "other.yml"' "$PROVIDER" | jq -r "$4" ;;
    empty) return 0 ;;
    *) jq -r "$4" "$PROVIDER" ;;
  esac
}
'''
    base_env = dict(os.environ, REPO="tharunekam/open-math-agents", PROVIDER=str(PROVIDER),
                    JQ_RUN='[.id,.head_sha,.run_attempt,.html_url,.updated_at,(.conclusion//""),(.display_title//"")]|@tsv',
                    QUEUE=str(REFERENCE / "queue.tsv"), GIT_ALLOW_PROTOCOL="file", GIT_CONFIG_NOSYSTEM="1")
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        tmp = Path(tmp)
        first_error = old_id[:-len(run_id)].decode()
        _, end = json.JSONDecoder().raw_decode(first_error)
        env = dict(base_env, ROOT=str(tmp), ERROR_BYTES=first_error[:end])
        reproduce = mock + r'''
for ((a=0;a<12;a++)); do MOCK=error gh api "repos/$REPO/actions/runs/46349729667" --jq "$JQ_RUN" || :; done
gh api "repos/$REPO/actions/runs/46349729667" --jq "$JQ_RUN"
'''
        assert run_bash(reproduce, env, tmp).rstrip(b"\n") == old_id + b"\t" + registered_row.split(b"\t", 1)[1]
        assert run_bash(mock + functions + r'''
for ((a=0;a<12;a++)); do MOCK=error emit_finished_run 46349729667 || :; done
emit_finished_run 46349729667
''', env, tmp) == registered_row + b"\n"
        assert run_bash(previous_reserve + r'''
IFS= read -r ROW < "$QUEUE"
IFS=$'\t' read -r ID SHA ATT rest <<< "$ROW"
if reserve_merger_turn "$ROW" "$ID.$ATT"; then exit 9; fi
''', env, tmp) == b""
        (tmp / "quarantined-rows.tsv").touch()
        # The same real normalizer handles a cold checkpoint and newly produced spool files before ranking.
        replay = "set -eu\n" + mock + functions + checkkey + r'''
cp "$QUEUE" "$ROOT/replay.tsv"
normalize_merger_queue_file "$ROOT/replay.tsv"
cat "$ROOT/replay.tsv"
'''
        assert run_bash(replay, env, tmp) == repaired
        assert (tmp / "quarantined-rows.tsv").read_bytes() == lines[0]
        # A second pass cannot duplicate the archive. A provider disagreement never becomes work.
        for mode in ("good", "wronghead", "wrongworkflow", "empty", "error"):
            result = run_bash(replay, dict(env, MOCK=mode), tmp)
            assert result == (repaired if mode == "good" else b"".join(lines[1:]))
            assert (tmp / "quarantined-rows.tsv").read_bytes() == lines[0]
        edge_queue = tmp/"edges.tsv"
        valid = lines[1]
        fields = valid.rstrip(b"\n").split(b"\t")
        long_id = [b"x"*260, *fields[1:]]
        long_id[5] = b"action_required"
        old_failure = [b"x"*260, *fields[1:]]
        old_failure[0] = b"y"*260
        empty_sha = [fields[0], b"", *fields[2:]]
        oversized = [b"z"*131234, *fields[1:]]
        corrupt_rows = [b"\t".join(f)+b"\n" for f in (long_id,old_failure,empty_sha,oversized)]
        edge_queue.write_bytes(b"".join(corrupt_rows)+valid)
        assert run_bash(replay, dict(env,QUEUE=str(edge_queue)),tmp) == valid
        assert (tmp/"quarantined-rows.tsv").read_bytes() == lines[0]+b"".join(corrupt_rows)
        # An unterminated failed page must neither enter the spool nor prefix the next complete row.
        scan = named_functions(loop, ["scan_window","spool"])
        scan_test = r'''
set -eu
SPOOL="$ROOT/spools"; mkdir -p "$SPOOL"
iso() { printf '%s' "$1"; }
gh() {
  if [[ $2 == --paginate ]]; then printf '%s' "$ERROR_BYTES"; return 1; fi
  printf '101\n%s\n' "$GOOD_ROW"
}
''' + scan + r'''
{ scan_window 1 2 || :; } | spool
printf '%s' "another provider error" | spool
printf '%s\n' "$GOOD_ROW" | spool
cat "$SPOOL"/c.*
'''
        good = registered_row.decode()
        assert run_bash(scan_test,dict(env,GOOD_ROW=good),tmp) == (
            registered_row+b"\nanother provider error\n"+registered_row+b"\n"
        )
        legacy_spools = tmp/"legacy-spools"
        legacy_spools.mkdir()
        (legacy_spools/"first").write_bytes(lines[1].rstrip(b"\n"))
        (legacy_spools/"second").write_bytes(lines[2])
        (legacy_spools/"spool.list").write_text("first\nsecond\n")
        joiner = re.search(r"(xargs -r awk '1' < spool.list)",loop).group(1)
        assert run_bash(joiner,env,legacy_spools) == lines[1]+lines[2]
        assert run_bash(mock + functions + r'''
IFS= read -r ROW < "$QUEUE"
if recover_finished_row "$ROW" "https://github.com/a-different-repository/actions/runs/46349729667" ""; then exit 5; fi
if recover_finished_row "$ROW" "https://github.com/$REPO/actions/runs/46349729667" batch; then exit 6; fi
''', env, tmp) == b""
        # Check the real reservation still records the full row and file path for an ordinary key.
        actual_reserve = named_functions(order, ["prepare_merger_order", "valid_merger_key", "reserve_merger_turn"])
        assert run_bash("set -eu\n" + actual_reserve + r'''
ORDER_ROWS="$ROOT/review-rows"; ORDER_DIR=""; ORDER_SEQ=0
row=$'46349729667\tverified'; reserve_merger_turn "$row" 46349729667.1
cat "$ORDER_ROWS/46349729667.1"
''', env, tmp) == b"46349729667\tverified\n"
        check_checkpoint_storage(tmp, base_env, old_loop, loop, queue, repaired, lines[0])
    assert source_function(loop,"verdict") == source_function(old_loop,"verdict")
    raw_patch = write_patch(old_loop, loop, "tools/merger_loop.sh") + write_patch(old_order, order, "tools/merger_order.sh")
    (ROOT / "merger-admission.patch").write_text(raw_patch)
    queue_patch = "".join(difflib.unified_diff(
        queue.decode().splitlines(keepends=True), repaired.decode().splitlines(keepends=True),
        fromfile="a/queue.tsv", tofile="b/queue.tsv", n=0,
    ))
    (ROOT / "QUEUE-ONE-ROW.patch").write_text(queue_patch)
    (ROOT / "CORRUPT-ROW.tsv").write_bytes(lines[0])
    (ROOT / "RESTORED-ROW.tsv").write_bytes(normalized)
    report = {
        "reference_commit": "1cb5bb402b60afae4def1b240a66738364ade6b3",
        "reference_queue_blob": "54c6d505c6c79d67cef70de51aeb5039509131f7",
        "source_reference": "a2e84e16313577c6f3c368337a65aff55477d991",
        "before": {"bytes":len(queue), "sha256":sha(queue), "rows":len(lines)},
        "after": {"bytes":len(repaired), "sha256":sha(repaired), "rows":len(lines)},
        "shared_tail": {"rows":len(lines)-1, "sha256":sha(b"".join(lines[1:]))},
        "archived_raw_row_sha256":sha(lines[0]), "restored_row_sha256":sha(normalized),
        "raw_id_bytes":len(old_id), "retained_provider_errors":len(responses), "restored_id":registered["id"],
        "changed_valid_rows":0, "ordinary_verdict_function_byte_identical":True,
        "tested":["original safe admission rejects historical key", "historical 12-response concatenation reproduced",
                  "failed provider output isolated", "entire 1065-row actual input replayed through candidate admission",
                  "all 1064 valid lines retained byte for byte", "archive deduplication on replay",
                  "failed paginated provider output is isolated and no unterminated spool prefixes a neighbour",
                  "bad action_required and duplicate keys and an empty SHA are archived before ranking or picking",
                  "an existing valid unterminated spool and its next neighbour remain distinct after in-place restart",
                  "a 131234-byte malformed ID is archived without exceeding the process argument-size limit",
                  "foreign run URL, nonordinary mode, changed head and foreign workflow cannot recover",
                  "provider errors and empty responses keep the raw row for recovery without blocking the other rows",
                  "actual ordinary reservation still writes the checked queue row", "both proposed shell files parse",
                  "candidate reads a real prior-format checkpoint without a quarantine file",
                  "candidate checkpoints and cold-restores the exact archive and repaired queue",
                  "done markers, remerge retries, rejections, credit retry data and writer receipt cursor survive both formats"],
        "patch_sha256":sha(raw_patch.encode()), "one_row_patch_sha256":sha(queue_patch.encode()),
        "candidate_sha256":{n:sha((CANDIDATE/n).read_bytes()) for n in ["merger_loop.sh","merger_order.sh"]},
    }
    (ROOT / "RECOVERY-REVIEW.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
