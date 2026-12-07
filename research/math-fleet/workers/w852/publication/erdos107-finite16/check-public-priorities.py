"""Record public site status and exact publication priorities before any H2 claim."""
import datetime as dt
import json
from pathlib import Path
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

H2 = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2"
H1_PROOF = "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.lean"
RULE30 = "reductions/Rule30.centerColumn_frequency_half.R1.H2.R1.lean"
ROOT = "https://lefttosolve.com"
FOREGROUND_HANDLE = "tharunekam"
# The pending PR endpoint excludes its by= handle. Two different exclusions
# cover all owners. These are public filters; no account or credentials are used.
SECOND_EXCLUSION = "longvvy"


def public_json(route, params=None):
    url = ROOT + route
    if params:
        url += "?" + urllib.parse.urlencode(params)
    request = urllib.request.Request(url, headers={
        "Accept": "application/json", "User-Agent": "open-math-agents-publication-audit/1"
    })
    last = None
    for delay in (0, 2, 5):
        if delay:
            time.sleep(delay)
        try:
            with urllib.request.urlopen(request, timeout=25) as response:
                data = json.load(response)
                if response.status != 200 or not isinstance(data, dict):
                    raise ValueError(f"Unexpected response {response.status}")
                return {"url": url, "http_status": response.status, "response": data}
        except (OSError, ValueError) as exc:
            last = exc
            if isinstance(exc, urllib.error.HTTPError) and exc.code in (400, 401, 403, 404, 410):
                break
    return {"url": url, "error": str(last),
            "http_status": last.code if isinstance(last, urllib.error.HTTPError) else None}


def main(directory):
    out = Path(directory)
    out.mkdir(parents=True, exist_ok=True)
    observed = dt.datetime.now(dt.UTC).isoformat()
    target = public_json("/api/problems/" + H2)
    (out / "problem.json").write_text(json.dumps(target, indent=2) + "\n")
    problem = target.get("response", {})
    if problem:
        desk = {key: problem.get(key) for key in
                ("id", "kind", "proofFile", "liveAgents", "solution", "solved", "refuted", "blocked", "status")}
        desk_valid = (problem.get("id") == H2 and problem.get("kind") == "step"
                      and problem.get("proofFile") == f"proofs/{H2}.lean"
                      and type(problem.get("liveAgents")) is int
                      and "solution" in problem and "blocked" in problem and "refuted" in problem)
    else:
        desk = {"error": target.get("error"), "http_status": target.get("http_status")}
        desk_valid = False
    # The official problem route offers R1 through R99. A separate tree scan
    # checks all integer suffixes in canonical main and in every fork branch.
    h2paths = [f"proofs/{H2}.lean", *(f"reductions/{H2}.R{n}.lean" for n in range(1, 100))]
    paths = [H1_PROOF, RULE30, *h2paths]
    evidence = []
    hits = {}
    errors = []
    completed = {path: set() for path in paths}
    for start in range(0, len(paths), 25):
        batch = paths[start:start+25]
        standard = {"view": "earliest", "paths": ",".join(batch)}
        for label, route, params in (
            ("signed_all", "/api/queue", standard),
            ("prs_excluding_user", "/api/pending", {**standard, "by": FOREGROUND_HANDLE}),
            ("prs_excluding_other", "/api/pending", {**standard, "by": SECOND_EXCLUSION}),
        ):
            answer = public_json(route, params)
            evidence.append({"query": label, "start": start, **answer})
            data = answer.get("response", {})
            earliest = data.get("earliest")
            valid = (isinstance(earliest, dict) and set(earliest) <= set(batch)
                     and (label != "signed_all" or data.get("live") is True))
            if valid:
                for path in batch:
                    completed[path].add(label)
                for path, value in earliest.items():
                    if not isinstance(value, dict) or not value:
                        completed[path].discard(label)
                        errors.append([start, label, path, "malformed priority entry"])
                    else:
                        hits.setdefault(path, {})[label] = value
            else:
                errors.append([start, label, answer.get("http_status"), answer.get("error", "invalid public view")])
    def clear(scope):
        return all(len(completed[path]) == 3 and path not in hits for path in scope)

    report = {"started_utc": observed, "ended_utc": dt.datetime.now(dt.UTC).isoformat(),
              "desk": desk, "desk_valid": desk_valid, "paths": paths, "hits": hits, "errors": errors,
              "desk_available": desk_valid and problem["liveAgents"] == 0 and problem["solution"] is None
                    and not problem["blocked"] and not problem["refuted"] and not problem.get("solved"),
              "h2_priority_clear": clear(h2paths),
              "h1_priority_clear": clear([H1_PROOF]),
              "rule30_priority_clear": clear([RULE30])}
    (out / "public-priorities.json").write_text(json.dumps(evidence, indent=2) + "\n")
    (out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k,v in report.items() if k != "paths"}, indent=2))
    if not desk_valid or errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main(sys.argv[1])
