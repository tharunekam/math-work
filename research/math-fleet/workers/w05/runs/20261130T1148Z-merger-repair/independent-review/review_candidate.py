"""Offline regression checks on the exact recorded merger sources and queue."""
import hashlib
import json
import os
import re
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REF = ROOT / "reference"
CAND = ROOT / "candidate/tools"
OUTPUT = ROOT / "independent-review"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def function(text, name):
    lines = text.splitlines(keepends=True)
    start = next(i for i, line in enumerate(lines) if line.startswith(name + "() {"))
    if lines[start].rstrip().endswith("}"):
        return lines[start]
    stop = next(i for i in range(start + 1, len(lines)) if lines[i].startswith("}"))
    return "".join(lines[start:stop + 1])


def main():
    loop = (CAND / "merger_loop.sh").read_text()
    order = (CAND / "merger_order.sh").read_text()
    picker = (REF / "merger_pick.sh").read_text()
    patch = (ROOT / "merger-admission.patch").read_bytes()
    queue = (REF / "queue.tsv").read_bytes()
    rows = queue.splitlines(keepends=True)
    clean = (ROOT / "RESTORED-ROW.tsv").read_bytes() + b"".join(rows[1:])
    run = json.loads((ROOT / "ORIGINAL-RUN.json").read_bytes())
    patch_sha = digest(patch)
    assert patch_sha == "7df2602761d083d0983b37e446621965d481c2e3b22d0a02cdef8987823b69fd"
    assert digest(loop.encode()) == "37f7e5eac0bbcb0f3d7e2c7444ccae2e43eb2982bb5d54d6a70e2051272c097f"
    assert digest(queue) == "78d92152df65ef7cb8bf6b9535ff6c90e18f621647e3d330d8ae8bee6ba85bf9"
    assert function(loop, "verdict") == function((REF / "merger_loop.sh").read_text(), "verdict")
    assert function(order, "ordered_verdict") == function((REF / "merger_order.sh").read_text(), "ordered_verdict")
    normalizer = "".join(function(loop, n) for n in (
        "emit_finished_run", "archive_invalid_row", "recover_finished_row", "normalize_merger_queue_file"))
    rank = "".join(function(picker, n) for n in (
        "rank_ordinary_review_rows", "rank_merger_queue", "load_sorted_merger_queue"))
    assert loop.index('normalize_merger_queue_file "$ROOT/queue.tsv"') < loop.index('mapfile -t QL <')
    assert loop.index('normalize_merger_queue_file "$SPOOL_FILE"') < loop.index('&& xargs -r cat < spool.list')
    jq_run = '[.id,.head_sha,.run_attempt,.html_url,.updated_at,(.conclusion//""),(.display_title//"")]|@tsv'
    mock = r'''
gh() {
  [[ $1 == api && $2 == "repos/$REPO/actions/runs/$RID" && $3 == --jq ]] || return 17
  jq -r "$4" "$PROVIDER"
}
'''
    report = {"patch_sha256": patch_sha, "loop_sha256": digest(loop.encode()), "order_sha256": digest(order.encode())}
    with tempfile.TemporaryDirectory(dir=OUTPUT) as folder:
        scratch = Path(folder)
        env = dict(os.environ, REPO=run["repository"]["full_name"], RID=str(run["id"]),
                   PROVIDER=str(ROOT / "ORIGINAL-RUN.json"), JQ_RUN=jq_run,
                   GIT_ALLOW_PROTOCOL="file", GIT_CONFIG_NOSYSTEM="1")

        def run_bash(code, work=scratch, **kw):
            complete = subprocess.run(["bash", "-c", "set -euo pipefail\n" + code], cwd=work,
                                      env=dict(env, ROOT=str(work), **kw), capture_output=True, timeout=45)
            assert complete.returncode == 0, complete.stderr.decode()[-1800:]
            return complete.stdout

        # The patch itself must regenerate the same two files whose function bodies are tested.
        (scratch / "tools").mkdir()
        for script in ("merger_order.sh", "merger_loop.sh"):
            (scratch / "tools" / script).write_bytes((REF / script).read_bytes())
        for args in (["--check"], []):
            subprocess.run(["git", "apply", *args, str(ROOT / "merger-admission.patch")],
                           cwd=scratch, capture_output=True, check=True)
        for script in ("merger_order.sh", "merger_loop.sh"):
            assert (scratch / "tools" / script).read_bytes() == (CAND / script).read_bytes()
        report["patch_applies_exactly"] = True

        raw = scratch / "queue.tsv"
        raw.write_bytes(queue)
        (scratch / "quarantined-rows.tsv").touch()
        run_bash(mock + normalizer + '\nnormalize_merger_queue_file "$ROOT/queue.tsv"')
        assert raw.read_bytes() == clean and (scratch / "quarantined-rows.tsv").read_bytes() == rows[0]
        report["historical_rows"] = len(rows)
        report["by_mode"] = dict(Counter(line[:-1].split(b"\t")[7].decode() or "ordinary" for line in rows))
        report["full_normalized_sha256"] = digest(clean)
        report["unchanged_tail_sha256"] = digest(b"".join(rows[1:]))

        # Compare ranking and duplicate receipts, using authentic picker code, for the entire queue.
        def dispatched(name, data, normalize):
            work = scratch / name
            (work / "done").mkdir(parents=True)
            (work / "base/tools").mkdir(parents=True)
            for f in ("quarantined-rows.tsv", "spool.list", "pending.txt"):
                (work / f).touch()
            (work / "all.tsv").write_bytes(data)
            body = rank + '\nDROPPED=0; QI=0; rank_merger_queue; load_sorted_merger_queue; printf "%s\\n" "${QL[@]}"'
            if normalize:
                body = mock + normalizer + '\nnormalize_merger_queue_file all.tsv\n' + body
            return run_bash(body, work), sorted(p.name for p in (work / "done").iterdir())

        ranked, receipts = dispatched("candidate", queue, True)
        expected, expected_receipts = dispatched("baseline", clean, False)
        assert ranked == expected and receipts == expected_receipts
        report["ranked_rows"] = len(ranked.splitlines())
        report["ranked_sha256"] = digest(ranked)
        report["duplicate_receipt_count"] = len(receipts)

        # First-page success, unterminated later-page failure, then a completely independent ordinary spool.
        (scratch / "spool").mkdir()
        scan = "".join(function(loop, n) for n in ("iso", "scan_window", "spool"))
        page = run_bash(scan + r'''
SPOOL="$ROOT/spool"
gh() { if [[ $2 == --paginate ]]; then printf '%s' error_without_newline; return 1; fi
       printf '101\n%s\n' "$FIRST"; }
{ scan_window 3 3 || :; } | spool
a=$(find "$SPOOL" -type f)
printf '%s' "$SECOND" | spool
b=$(find "$SPOOL" -type f ! -path "$a")
printf '%s\n%s\n' "$a" "$b" | xargs -r cat
''', FIRST=clean.splitlines()[0].decode(), SECOND=rows[1][:-1].decode())
        assert page == clean.splitlines(keepends=True)[0] + rows[1]
        report["failed_paginated_stdout_discarded_and_adjacent_row_exact"] = True

        # Oversized key, duplicate, and empty SHA must leave the original regular record untouched.
        fields = rows[1][:-1].split(b"\t")
        too_long = [b"p"*260, *fields[1:]]; too_long[5] = b"action_required"
        duplicate = [b"d"*260, *fields[1:]]
        empty = [fields[0], b"", *fields[2:]]
        bad = [b"\t".join(f) + b"\n" for f in (too_long, duplicate, empty)]
        edge = scratch/"edges.tsv"; edge.write_bytes(b"".join(bad) + rows[1])
        run_bash(mock + normalizer + '\nnormalize_merger_queue_file edges.tsv')
        assert edge.read_bytes() == rows[1] and (scratch/"quarantined-rows.tsv").read_bytes() == rows[0] + b"".join(bad)
        report["unsafe_rows_preserved_before_ranking"] = len(bad)

        # With an exact successful provider record, recovery must happen before coalescing on its real head.
        old = clean.splitlines()[0].split(b"\t")
        old[5] = b"success"; prefixed = old.copy(); prefixed[0] = b"prefix error " + old[0]
        wanted = b"\t".join(old) + b"\n"
        (scratch/"same.tsv").write_bytes(b"\t".join(prefixed) + b"\n")
        (scratch/"success.json").write_text(json.dumps({**run, "conclusion":"success"}))
        coalesced = run_bash(mock + normalizer + function(picker, "pick_merger_row") + r'''
normalize_merger_queue_file same.tsv
mapfile -t QL < same.tsv
declare -A SLOT_HEADS=([1]="$BUSY_HEAD"); declare -A HELD_BATCH_ROWS=()
NOW=0; QI=0; SLOTS=16; COALESCE_REVIEWS=1; OMA_ORDER_MODE=use
if pick_merger_row; then exit 19; fi
SLOT_HEADS=(); pick_merger_row
printf '%s\n' "$PICKED_HEAD"
''', PROVIDER=str(scratch/"success.json"), BUSY_HEAD=f"3.{run['head_sha']}")
        assert (scratch/"same.tsv").read_bytes() == wanted
        assert coalesced == f"3.{run['head_sha']}\n".encode()
        report["recovered_success_deferred_for_busy_head_then_selected_after_release"] = True

        # Exercise the supplied checkpoint recipe separately, with all generated outputs isolated.
        copied=scratch/"suite"; copied.mkdir()
        (copied/"reference").symlink_to(REF, target_is_directory=True)
        (copied/"candidate").symlink_to(ROOT/"candidate", target_is_directory=True)
        for name in ("review_recovery.py","ORIGINAL-RUN.json"):
            (copied/name).write_bytes((ROOT/name).read_bytes())
        suite=subprocess.run(["python3","-B",str(copied/"review_recovery.py")],cwd=copied,
                             env=env,capture_output=True,timeout=55)
        assert suite.returncode==0,suite.stderr.decode()[-1600:]
        assert json.loads(suite.stdout)==json.loads((ROOT/"RECOVERY-REVIEW.json").read_bytes())
        report["legacy_to_new_to_cold_checkpoint_regression"] = "passed in a separate file-only Git remote"
    report["scope"] = "Offline dispatcher admission and checkpoint tests. No live workflow, proof verdict, merge, or credit was run."
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
