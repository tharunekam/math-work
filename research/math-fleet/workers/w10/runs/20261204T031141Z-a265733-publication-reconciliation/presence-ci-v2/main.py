"""Census of one exact proof file at listed, immutable public batch heads."""
from hashlib import sha1, sha256
from pathlib import Path
import os
import sys
from time import sleep

from query import ABSENT, PRESENT, TARGET, CALIBRATION_RESPONSE_SHA256, inspect, now, require, write_json
from roster import sample


HERE = Path(__file__).resolve().parent
HELPER = "0264420b064a7ab2dffad3313f31ce2fcea9e065"


def run(results):
    results.mkdir(parents=True, exist_ok=True)
    report = {"status": "incomplete", "started_utc": now(), "workflow_commit": os.environ.get("GITHUB_SHA"),
              "workflow_run": os.environ.get("GITHUB_RUN_ID"), "workflow_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
              "target": TARGET, "calibration_run": 47263564228, "calibration_response_sha256": CALIBRATION_RESPONSE_SHA256,
              "helper_git_oid": HELPER, "passes": {}, "queries": [], "positive_witnesses": [],
              "scope": "GitHub-reported file presence at advertised public PR heads and sampled main across non-atomic times. "
                       "Eligible PRs with no ref advertised by a successful Git listing are recorded as nohead under "
                       "the canonical batch helper's separate cannot-land category. They have no file-presence verdict. "
                       "Search-index lag, future changes, historical deletions, nonbatch PRs, site receipts, and publisher "
                       "ownership require separate reconciliation."}
    out = results / "census.json"
    write_json(out, report)
    cache = {}
    previous = {}
    rate = None
    try:
        raw = (HERE / "batch_lib.sh").read_bytes()
        require(sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == HELPER,
                "Canonical batch helper blob mismatch")
        token = os.environ.get("GH_TOKEN")
        require(bool(token), "Ordinary read token unavailable")
        for phase in ("baseline", "refresh"):
            directory = results / phase
            directory.mkdir()
            stage = {"started_utc": now()}
            report["passes"][phase] = stage
            write_json(out, report)
            roster, main = sample(directory, token)
            members = {n: row["head"] for n, row in roster.items()}
            nohead = sorted((n for n, head in members.items() if head is None), key=int)
            write_json(directory / "observed-roster.json", {"main": main, "pulls": roster})
            stage.update(observed_utc=now(), main_commit=main, eligible_prs=len(members),
                         advertised_prs=len(members) - len(nohead), nohead_count=len(nohead), nohead=nohead,
                         roster_sha256=sha256((directory / "observed-roster.json").read_bytes()).hexdigest())
            if phase == "refresh":
                stage.update(new_prs=sorted(members.keys()-previous.keys(), key=int),
                             removed_prs=sorted(previous.keys()-members.keys(), key=int),
                             restored_advertisements=sorted((n for n in members.keys() & previous.keys()
                                                            if previous[n] is None and members[n] is not None), key=int),
                             lost_advertisements=sorted((n for n in members.keys() & previous.keys()
                                                        if previous[n] is not None and members[n] is None), key=int),
                             changed_heads=sorted((n for n in members.keys() & previous.keys()
                                                   if members[n] != previous[n]), key=int))
            all_oids = {oid for oid in members.values() if oid is not None} | {main}
            todo = sorted(all_oids - cache.keys())
            stage.update(unique_heads_including_main=len(all_oids), fresh_lookups=len(todo))
            write_json(out, report)
            for first in range(0, len(todo), 50):
                require(rate is None or min(rate["remaining"], rate.get("header_remaining", rate["remaining"])) > 0,
                        "GraphQL primary budget exhausted")
                if rate is not None:
                    sleep(1)
                batch = todo[first:first + 50]
                name = f"query-{len(report['queries']) + 1:04d}"
                report["queries"].append(name)
                write_json(out, report)
                rows, rate = inspect(results / name, batch, token)
                for i, oid in enumerate(batch):
                    cache[oid] = {**rows[oid], "evidence": name, "alias": f"h{i}"}
                write_json(results / "observations.json", cache)
                hits = {oid for oid in batch if cache[oid]["status"] == PRESENT}
                if hits:
                    if main in hits:
                        report["positive_witnesses"].append({"ref": "main", "commit": main, **cache[main]})
                    for n, row in roster.items():
                        if row["head"] in hits:
                            report["positive_witnesses"].append({"pull": int(n), **row, **cache[row["head"]]})
                    report["status"] = "exact_file_present_hold_for_changed_file_reconciliation"
                    break
                print(f"{phase}: {min(first+50,len(todo))}/{len(todo)} fresh heads classified", flush=True)
                write_json(out, report)
            if report["positive_witnesses"]:
                break
            require(all(oid in cache and cache[oid]["status"] == ABSENT for oid in all_oids),
                    "An eligible head or main is unknown")
            stage["all_advertised_heads_and_main_reported_absent"] = True
            stage["completed_utc"] = now()
            write_json(out, report)
            previous = members
        if not report["positive_witnesses"]:
            require(report["passes"]["refresh"]["all_advertised_heads_and_main_reported_absent"] is True,
                    "Complete refreshed observation required")
            report["status"] = "github_reported_absent_at_all_advertised_refreshed_heads"
    except Exception as err:
        report["error"] = f"{type(err).__name__}: {err}"
    finally:
        report["finished_utc"] = now()
        report["unique_classified_heads"] = len(cache)
        write_json(out, report)
    print(report["status"], flush=True)
    return int(report["status"] == "incomplete")


if __name__ == "__main__":
    raise SystemExit(run(Path(sys.argv[1]).resolve()))
