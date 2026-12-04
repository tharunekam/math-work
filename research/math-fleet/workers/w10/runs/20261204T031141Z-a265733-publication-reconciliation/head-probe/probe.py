"""One public GitHub GraphQL query to calibrate immutable file lookups."""
from datetime import datetime, timezone
from hashlib import sha256
from http.client import HTTPException, HTTPSConnection
import json
import os
from pathlib import Path
import sys


VARIABLES = {
    "base": "e61e86bef86176b0eb2b0ba4987c83a481f344eb",
    "head": "8ac82605cefd67580d5665dbace81774d188f5d7",
    "prerequisite": "reductions/oeis-a265733.R1.lean",
    "proof": "proofs/oeis-a265733.R1.H1.lean",
}
BASE_TREE = "4212e7ea50f09c0d2496dfa4527919a648565bc3"
FORK_TREE = "a7638ab1238c10b93e5215d5bc0f3ca545601f5b"
CONTROL = "98999fa5c80049f5c64c68126e25370ff4d65bf1"
PROOF = "0021c5f02293ab3615a4fb18fe1ff93492c21642"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate(reply):
    require(isinstance(reply, dict) and ("errors" not in reply or reply["errors"] == []),
            "GraphQL returned errors or an invalid response")
    data = reply["data"]
    for alias, owner, oid, tree in (
        ("canonical", "lefttosolve2", VARIABLES["base"], BASE_TREE),
        ("fork", "tharunekam", VARIABLES["head"], FORK_TREE),
    ):
        repo = data[alias]
        require(repo["nameWithOwner"] == owner + "/open-math-agents" and repo["isPrivate"] is False,
                f"{alias} public repository identity mismatch")
        head = repo["head"]
        require(head["__typename"] == "Commit" and head["oid"] == oid and head["tree"]["oid"] == tree,
                f"{alias} immutable commit or tree mismatch")
    canonical = data["canonical"]["head"]
    require(canonical["control"] == {"oid": CONTROL, "object": {"__typename": "Blob"}},
            "Canonical positive control did not resolve the registered prerequisite blob")
    require(canonical["target"] is None, "Canonical negative control did not return explicit null")
    require(data["fork"]["head"]["target"] == {"oid": PROOF, "object": {"__typename": "Blob"}},
            "Fork positive control did not resolve the expected proof blob")
    limit = data["rateLimit"]
    require(all(type(limit[k]) is int and limit[k] >= 0 for k in ("cost", "remaining")),
            "Rate-limit counters were missing or invalid")
    require(datetime.fromisoformat(limit["resetAt"]).tzinfo is not None, "Rate-limit reset time was invalid")
    return limit


def main(results):
    results.mkdir(parents=True, exist_ok=True)
    query = Path(__file__).with_name("calibration.graphql").read_text()
    request = json.dumps({"operationName": "HeadPathCalibration", "query": query, "variables": VARIABLES}).encode()
    (results / "request.json").write_bytes(request)
    receipt = {"outcome": "inconclusive", "run": os.environ.get("GITHUB_RUN_ID"),
               "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "workflow_commit": os.environ.get("GITHUB_SHA"),
               "started_utc": datetime.now(timezone.utc).isoformat(), "query_attempts": 0,
               "request_sha256": sha256(request).hexdigest(), "scope": "two immutable public control commits"}
    connection = HTTPSConnection("api.github.com", timeout=45)
    try:
        token = os.environ.get("GH_TOKEN")
        require(bool(token), "Read token unavailable")
        receipt["query_attempts"] = 1
        connection.request("POST", "/graphql", body=request, headers={
            "Authorization": "Bearer " + token, "Content-Type": "application/json",
            "Accept": "application/json", "User-Agent": "math-work-head-path-calibration"})
        response = connection.getresponse()
        receipt["http_status"] = response.status
        receipt["response_headers"] = {k.lower(): v for k, v in response.getheaders()
                                       if k.lower() in {"date", "retry-after", "x-github-request-id",
                                                        "x-ratelimit-limit", "x-ratelimit-remaining",
                                                        "x-ratelimit-reset", "x-ratelimit-resource"}}
        raw = response.read()
        (results / "response.raw").write_bytes(raw)
        receipt["response_sha256"] = sha256(raw).hexdigest()
        require(response.status == 200, f"HTTP {response.status}")
        receipt["rate_limit"] = validate(json.loads(raw))
        receipt["validated"] = {"canonical_commit": VARIABLES["base"], "canonical_tree": BASE_TREE,
                                "canonical_prerequisite_blob": CONTROL, "canonical_target_explicit_null": True,
                                "fork_commit": VARIABLES["head"], "fork_tree": FORK_TREE, "fork_proof_blob": PROOF}
        receipt["outcome"] = "two_control_commits_passed"
    except (OSError, HTTPException, ValueError, TypeError, KeyError) as error:
        receipt["reason"] = str(error)
    finally:
        connection.close()
        receipt["finished_utc"] = datetime.now(timezone.utc).isoformat()
        (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(receipt["outcome"])
    return int(receipt["outcome"] == "inconclusive")


if __name__ == "__main__":
    raise SystemExit(main(Path(sys.argv[1])))
