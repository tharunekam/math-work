"""Read-only inventory of other contributors' exact A265733 proof paths."""
import argparse
from datetime import datetime, timedelta, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

REPO = "lefttosolve2/open-math-agents"
PIN = "e61e86bef86176b0eb2b0ba4987c83a481f344eb"
LIBRARY_BLOB = "0264420b064a7ab2dffad3313f31ce2fcea9e065"
TARGET = "proofs/oeis-a265733.R1.H1.lean"
SHA = re.compile(r"[0-9a-f]{40}")
HERE = Path(__file__).resolve().parent


def now():
    return datetime.now(timezone.utc).isoformat()


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write_record(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def read_queue(path):
    entries = {}
    for line in path.read_text().splitlines():
        fields = line.split()
        if len(fields) < 3 or not fields[0].isdecimal() or fields[0] in entries:
            raise ValueError("Incomplete or duplicated queue entry")
        datetime.fromisoformat(fields[2])
        entries[fields[0]] = fields[1:3]
    if not entries:
        raise ValueError("The search returned an empty batch inventory")
    return entries


def read_heads(path):
    heads = {}
    for line in path.read_text().splitlines():
        parts = line.split()
        if len(parts) != 2 or not SHA.fullmatch(parts[0]):
            raise ValueError("Invalid pull-ref identity")
        match = re.fullmatch(r"refs/pull/([1-9][0-9]*)/head", parts[1])
        if not match or match[1] in heads:
            raise ValueError("Unexpected or duplicated pull ref")
        heads[match[1]] = parts[0]
    return heads


def inspect_map(folder, work):
    queue = read_queue(folder / "queue.tsv")
    base = folder / "paths.tsv"
    heads = read_heads(folder / "paths.tsv.heads")
    missing = set((folder / "paths.tsv.missing").read_text().split())
    nohead = set((folder / "paths.tsv.nohead").read_text().split())
    partial = (folder / "paths.tsv.partial").exists()
    if not set(heads) <= set(queue) or not (missing | nohead) <= set(queue):
        raise ValueError("Map contains a pull number outside inventory")
    filenames = {n: set() for n in queue}
    matches = []
    with base.open() as lines:
        for line in lines:
            path, n, author, opened = line.rstrip("\n").rsplit("\t", 3)
            if n not in queue or [author, opened] != queue[n]:
                raise ValueError("Map metadata disagrees with queue")
            filenames[n].add(path)
            if path == TARGET:
                matches.append({"pr": int(n), "head": heads.get(n), "author": author,
                                "opened": opened, "url": f"https://github.com/{REPO}/pull/{n}"})
    verified = 0
    for n, head in heads.items():
        if n in missing or n in nohead:
            continue
        kept = work / ".git" / "oma-open-map" / head
        if not kept.is_file() or set(filter(None, kept.read_text().splitlines())) != filenames[n]:
            raise ValueError(f"Missing or inconsistent immutable diff for PR {n}")
        verified += 1
    if missing & nohead or set(queue) != set(heads) | missing | nohead:
        raise ValueError("Unaccounted inventory identities")
    exclusions = {n: ("no_ancestry_shared_with_main_in_full_clone" if n in heads
                      else "no_pull_head_advertised_by_github") for n in sorted(nohead)}
    complete = not partial and not missing and verified == len(queue) - len(nohead)
    return ({"queue_count": len(queue), "resolved_heads": len(heads),
             "verified_head_diffs": verified, "partial": partial,
             "missing": sorted(missing), "excluded_unlandable": exclusions,
             "all_paths_mapped": complete, "exact_hits": matches,
             "queue_sha256": digest(folder / "queue.tsv"), "heads_sha256": digest(folder / "paths.tsv.heads"),
             "map_sha256": digest(base)}, heads)


def run_census(results, work):
    library = HERE / "batch_lib.sh"
    raw = library.read_bytes()
    lib_id = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
    if lib_id != LIBRARY_BLOB:
        raise ValueError("Canonical census helper identity mismatch")
    results.mkdir(parents=True, exist_ok=True)
    record = {"status": "incomplete", "target": TARGET, "pinned_canonical": PIN,
              "canonical_helper_blob": lib_id, "canonical_helper_sha256": digest(library),
              "workflow_commit": os.environ.get("GITHUB_SHA"), "started_utc": now(),
              "passes": {}, "site_receipts_checked": False, "remote_mutations": 0}
    report = results / "census.json"
    write_record(report, record)
    public = {k: v for k, v in os.environ.items() if k not in
              {"GH_TOKEN", "GITHUB_TOKEN", "GH_ENTERPRISE_TOKEN", "GITHUB_ENTERPRISE_TOKEN"}}
    public.update(GIT_TERMINAL_PROMPT="0", GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
                  GIT_NO_LAZY_FETCH="1", LC_ALL="C.UTF-8")
    search_env = dict(public, GH_TOKEN=os.environ.get("GH_TOKEN", ""), GH_PROMPT_DISABLED="1", GH_HOST="github.com")
    public.update(BATCH_MAP_SECONDS="1200", BATCH_MAP_DIFF_SECONDS="750", BATCH_MAP_LS_SECONDS="75")
    search_env.update(BATCH_LIST_SECONDS="550", BATCH_LIST_RETRY_SLEEP="10", BATCH_LIST_GAP="2")

    def logged(args, file, budget, env=public):
        with file.open("wb") as output:
            ret = subprocess.run(["timeout", "--kill-after=10", str(budget), *args], env=env,
                                 stdout=output, stderr=subprocess.STDOUT, check=False)
        if ret.returncode:
            raise RuntimeError(f"{file.name} exited {ret.returncode}; inspect artifact")

    def git_value(*args):
        return subprocess.check_output(["git", "-C", str(work), *args], env=public,
                                       text=True, timeout=40).strip()

    def query(count_file):
        logged(["gh", "api", "--method", "GET", "search/issues", "-f",
                f'q=repo:{REPO} is:pr is:open base:main in:title "[batch]"', "-f", "per_page=1",
                "--jq", "{total_count, incomplete_results}"], count_file, 35, search_env)
        value = json.loads(count_file.read_text())
        if value.get("incomplete_results") is not False or type(value.get("total_count")) is not int:
            raise ValueError("GitHub returned an incomplete search count")
        return value["total_count"]

    def recent_queue(folder, lower):
        # An open upper bound keeps a PR in scope if it changes twice during this pass.
        # GitHub searches for words; match the literal eligible title prefix locally.
        time_filter = f"updated:>={lower}"
        seen = {}
        total = None
        for page in range(1, 11):
            page_file = folder / f"updated-page-{page}.json"
            logged(["gh", "api", "--method", "GET", "search/issues", "-f",
                    f'q=repo:{REPO} is:pr is:open base:main in:title "[batch]" {time_filter}',
                    "-f", "per_page=100", "-f", f"page={page}", "-f", "sort=updated", "-f", "order=asc",
                    "--jq", "{total_count, incomplete_results, items:[.items[]|{number,title,author:.user.login,created_at,updated_at}]}"],
                   page_file, 60, search_env)
            reply = json.loads(page_file.read_text())
            count = reply["total_count"]
            if reply["incomplete_results"] is not False or type(count) is not int or not 0 <= count <= 1000:
                raise ValueError("Terminal changed-since search exceeded complete bounded coverage")
            if total is not None and total != count:
                raise ValueError("Terminal changed-since count moved during pagination")
            total = count
            for pr in reply["items"]:
                n = pr["number"]
                if n in seen or type(n) is not int or n <= 0:
                    raise ValueError("Invalid or duplicated terminal PR")
                seen[n] = pr
            if len(seen) == total:
                break
        if total != len(seen):
            raise ValueError("Terminal update pagination did not cover every search item")
        eligible = [pr for pr in seen.values() if re.match(r"^\s*\[batch\]", pr["title"], re.I)]
        with (folder / "queue.tsv").open("w") as out:
            for pr in sorted(eligible, key=lambda row: (row["created_at"], row["number"])):
                if not isinstance(pr["author"], str) or not pr["author"] or any(c.isspace() for c in pr["author"]):
                    raise ValueError("Missing or ambiguous public GitHub author")
                datetime.fromisoformat(pr["created_at"])
                out.write(f'{pr["number"]} {pr["author"]} {pr["created_at"]}\n')
        return len(eligible)

    def terminal_heads(folder, members):
        # Re-resolve all known pull refs independently of the search index.
        # This catches a new head even if its updated_at change has not appeared in search yet.
        keys = sorted(members, key=int)
        observed = {}
        with (folder / "roster-heads.tsv").open("w") as output:
            for first in range(0, len(keys), 400):
                requested = keys[first:first + 400]
                part = folder / f"heads-chunk-{first // 400 + 1}.tsv"
                args = ["git", "-C", str(work), "ls-remote", "--refs", "origin"]
                logged(args + [f"refs/pull/{n}/head" for n in requested], part, 90)
                rows = read_heads(part)
                if not set(rows) <= set(requested):
                    raise ValueError("Terminal ls-remote returned an unrequested pull ref")
                observed.update(rows)
                output.write(part.read_text())
        return observed

    def map_folder(folder, budget):
        logged(["bash", "-uo", "pipefail", "-c",
                'source "$1" || exit 1; WS=$2; REPO=$3; build_open_paths "$4" "$5"',
                "map-batches", str(library), str(work), REPO,
                str(folder / "queue.tsv"), str(folder / "paths.tsv")], folder / "map.log", budget)
        summary, heads = inspect_map(folder, work)
        main = git_value("rev-parse", "refs/batch/main")
        summary.update(finished_utc=now(), canonical_main_used=main,
                       canonical_target_listing=git_value("ls-tree", main, "--", TARGET))
        return summary, heads

    try:
        if not search_env["GH_TOKEN"]:
            raise ValueError("Ordinary workflow read token unavailable")
        record["initial_search_count"] = query(results / "initial-api-count.json")
        if record["initial_search_count"] < 1:
            raise ValueError("Public canonical inventory unavailable")
        # Pull-request commits are data. No PR worktree is materialized or executed.
        logged(["git", "clone", "--no-checkout", "--no-tags", "--single-branch", "--branch", "main",
                "--filter=blob:none", f"https://github.com/{REPO}.git", str(work)],
               results / "clone.log", 650)
        if git_value("rev-parse", "--is-shallow-repository") != "false":
            raise ValueError("Full commit ancestry is required for pull merge bases")
        if git_value("rev-parse", f"{PIN}:tools/batch_lib.sh") != LIBRARY_BLOB:
            raise ValueError("Pinned canonical tree does not supply the helper")
        initial_main = git_value("rev-parse", "refs/remotes/origin/main")
        record["initial_canonical_main"] = initial_main
        record["initial_canonical_target"] = git_value("ls-tree", initial_main, "--", TARGET)
        if record["initial_canonical_target"]:
            record["status"] = "exact_path_observed_hold_for_reconciliation"
            record["positive_witness_at"] = "initial_canonical_main"
        predecessor = {}
        for name, budget in (("baseline", 2400), ("refresh", 1600)):
            if record["status"] != "incomplete":
                break
            folder = results / name
            folder.mkdir()
            stage = {"started_utc": now()}
            record["passes"][name] = stage
            write_record(report, record)
            # No token is supplied to Git, any PR head, or the diff process.
            logged(["bash", "-uo", "pipefail", "-c",
                    'source "$1" || exit 1; REPO=$2; list_open_batches "$3"',
                    "list-batches", str(library), REPO, str(folder / "queue.tsv")],
                   folder / "inventory.log", 630, search_env)
            stage["queue_count"] = len(read_queue(folder / "queue.tsv"))
            stage["inventory_finished_utc"] = now()
            write_record(report, record)
            snap, heads = map_folder(folder, budget)
            stage.update(snap)
            if stage["exact_hits"] or stage["canonical_target_listing"]:
                record["status"] = "exact_path_observed_hold_for_reconciliation"
                record["positive_witness_at"] = name
                break
            if name == "refresh":
                stage["changed_heads"] = sorted(n for n in predecessor.keys() & heads.keys()
                                                if predecessor[n] != heads[n])
                stage["newly_seen"] = sorted(heads.keys() - predecessor.keys())
                stage["no_longer_seen"] = sorted(predecessor.keys() - heads.keys())
            predecessor = heads
            write_record(report, record)
        if record["status"] == "incomplete":
            final = record["passes"]["refresh"]
            if not final["all_paths_mapped"]:
                raise ValueError("Incomplete refreshed inventory or unreadable pull heads")
            start = datetime.fromisoformat(final["started_utc"]) - timedelta(minutes=2)
            delta = {"updated_at_lower_inclusive": start.strftime("%Y-%m-%dT%H:%M:%SZ"),
                     "search_started_utc": now()}
            record["terminal_updates"] = delta
            folder = results / "terminal"
            folder.mkdir()
            count = recent_queue(folder, delta["updated_at_lower_inclusive"])
            delta["search_finished_utc"] = now()
            updated = read_queue(folder / "queue.tsv") if count else {}
            (folder / "queue.tsv").rename(folder / "recent-queue.tsv")
            roster = read_queue(results / "refresh" / "queue.tsv") | updated
            delta["known_roster_count"] = len(roster)
            resolved = terminal_heads(folder, roster)
            delta["roster_heads_finished_utc"] = now()
            delta["known_roster_heads_sha256"] = digest(folder / "roster-heads.tsv")
            moved = {n for n in roster if resolved.get(n) != predecessor.get(n)}
            delta["moved_or_newly_resolved_heads"] = sorted(moved, key=int)
            delta["updated_search_eligible_count"] = count
            remap = updated.keys() | moved
            delta["eligible_count"] = len(remap)
            with (folder / "queue.tsv").open("w") as queue:
                for n in sorted(remap, key=int):
                    queue.write(f"{n} {roster[n][0]} {roster[n][1]}\n")
            if delta["eligible_count"]:
                snap, remapped_heads = map_folder(folder, 850)
                delta.update(snap)
                expected_heads = {n: resolved[n] for n in remap if n in resolved}
                delta["remap_matches_observed_refs"] = remapped_heads == expected_heads
                if not delta["exact_hits"] and not delta["canonical_target_listing"]:
                    if not delta["all_paths_mapped"]:
                        raise ValueError("Incomplete mapping of terminal updated pull requests")
                    if not delta["remap_matches_observed_refs"]:
                        raise ValueError("A terminal pull head moved during remapping")
            else:
                delta.update(all_paths_mapped=True, exact_hits=[], excluded_unlandable={})
            record["terminal_search_count_diagnostic"] = query(results / "terminal-api-count.json")
            logged(["git", "-C", str(work), "fetch", "--no-tags", "--no-write-fetch-head", "--filter=blob:none",
                    "origin", "+refs/heads/main:refs/batch/terminal-main"],
                   results / "terminal-main.log", 100)
            base = git_value("rev-parse", "refs/batch/terminal-main")
            record["terminal_canonical_main"] = base
            record["terminal_canonical_target"] = git_value("ls-tree", base, "--", TARGET)
            record["checkout_was_pinned_to_ancestor"] = subprocess.run(
                ["git", "-C", str(work), "merge-base", "--is-ancestor", PIN, base],
                env=public, timeout=30, check=False).returncode == 0
            if delta["exact_hits"] or delta.get("canonical_target_listing") or record["terminal_canonical_target"]:
                record["status"] = "exact_path_observed_hold_for_reconciliation"
                record["positive_witness_at"] = "terminal"
            elif record["checkout_was_pinned_to_ancestor"]:
                record["status"] = "absent_from_complete_refreshed_eligible_batch_snapshot"
            else:
                raise ValueError("Observed base does not contain the pinned canonical ancestor")
        record["observation_limit"] = "The result covers exact recorded Git heads across non-atomic observation windows. GitHub search-index latency, subsequent head or eligibility changes, and signed site receipts require pre-filing reconciliation."
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as exc:
        record["error"] = str(exc)
    finally:
        record["finished_utc"] = now()
        write_record(report, record)
        print(json.dumps({k: record.get(k) for k in ("status", "error", "finished_utc")}))
    return 1 if record["status"] == "incomplete" else 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--results", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    options = parser.parse_args()
    sys.exit(run_census(options.results.resolve(), options.work.resolve()))
