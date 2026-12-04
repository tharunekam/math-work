"""One read-only GraphQL batch with controls bound to the observed calibration."""
from datetime import datetime, timezone
from hashlib import sha256
from http.client import HTTPSConnection
import json
from pathlib import Path
import re


SHA = re.compile(r"[0-9a-f]{40}")
BASE = "e61e86bef86176b0eb2b0ba4987c83a481f344eb"
BASE_TREE = "4212e7ea50f09c0d2496dfa4527919a648565bc3"
PREREQUISITE = "reductions/oeis-a265733.R1.lean"
PREREQUISITE_BLOB = "98999fa5c80049f5c64c68126e25370ff4d65bf1"
FORK = "8ac82605cefd67580d5665dbace81774d188f5d7"
FORK_TREE = "a7638ab1238c10b93e5215d5bc0f3ca545601f5b"
FORK_BLOB = "0021c5f02293ab3615a4fb18fe1ff93492c21642"
TARGET = "proofs/oeis-a265733.R1.H1.lean"
NEGATIVE_MESSAGE = f"Could not resolve file for path '{TARGET}'."
ABSENT = "GitHub-reported absent at this immutable head"
PRESENT = "blob present at this immutable head"
CALIBRATION_RESPONSE_SHA256 = "8a0ab2838db349afed740844c725aabdd44ca665c7612274939fe1d813047a6d"

TEMPLATE = """query Presence($base: GitObjectID!, $fork: GitObjectID!, $proof: String!, $prereq: String!) {
  canonical: repository(owner: "lefttosolve2", name: "open-math-agents") {
    nameWithOwner isPrivate
    head: object(oid: $base) {
      __typename oid ... on Commit { tree { oid }
        control: file(path: $prereq) { oid object { __typename } }
        target: file(path: $proof) { oid object { __typename } }
      }
    }
    HEAD_FIELDS
  }
  fork: repository(owner: "tharunekam", name: "open-math-agents") {
    nameWithOwner isPrivate
    head: object(oid: $fork) { __typename oid ... on Commit { tree { oid }
      target: file(path: $proof) { oid object { __typename } }
    } }
  }
  rateLimit { cost remaining resetAt }
}
"""


def now():
    return datetime.now(timezone.utc).isoformat()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def request(sha_list):
    require(1 <= len(sha_list) <= 50 and len(set(sha_list)) == len(sha_list), "Invalid batch size or repeated SHA")
    fields = []
    for i, oid in enumerate(sha_list):
        require(isinstance(oid, str) and SHA.fullmatch(oid), "Invalid commit OID")
        fields.append(f'h{i}: object(oid: "{oid}") {{ __typename oid ... on Commit {{ tree {{ oid }} '
                      'target: file(path: $proof) { oid object { __typename } } } }')
    return {"operationName": "Presence", "query": TEMPLATE.replace("HEAD_FIELDS", "\n    ".join(fields)),
            "variables": {"base": BASE, "fork": FORK, "proof": TARGET, "prereq": PREREQUISITE}}


def commit(obj, oid):
    require(obj["__typename"] == "Commit" and obj["oid"] == oid, f"Unresolved/mismatched commit {oid}")
    tree = obj["tree"]["oid"]
    require(isinstance(tree, str) and SHA.fullmatch(tree), f"Invalid root tree for {oid}")
    return tree


def blob(obj):
    require(obj["object"]["__typename"] == "Blob" and isinstance(obj["oid"], str)
            and SHA.fullmatch(obj["oid"]), "Target did not resolve to a Git blob")
    return obj["oid"]


def classify(reply, sha_list):
    data, errors = reply["data"], reply["errors"]
    require(isinstance(errors, list), "Missing expected GraphQL field error data")
    can, fork = data["canonical"], data["fork"]
    for repo, owner in ((can, "lefttosolve2"), (fork, "tharunekam")):
        require(repo["nameWithOwner"] == owner + "/open-math-agents" and repo["isPrivate"] is False,
                "Unexpected public repository identity")
    anchor, other = can["head"], fork["head"]
    require(commit(anchor, BASE) == BASE_TREE and blob(anchor["control"]) == PREREQUISITE_BLOB,
            "Canonical positive control did not match pinned tree and prerequisite")
    require(anchor["target"] is None, "Canonical calibrated negative control differed")
    require(commit(other, FORK) == FORK_TREE and blob(other["target"]) == FORK_BLOB,
            "Fork positive control did not match pinned tree and proof")

    # Match every null against exactly one field-local calibrated error. Errors
    # outside these fields, additional errors and silent nulls fail the batch.
    expected_error_paths = {("canonical", "head", "target")}
    observations = {}
    for i, oid in enumerate(sha_list):
        alias = f"h{i}"
        obj = can[alias]
        tree = commit(obj, oid)
        target = obj["target"]
        if target is None:
            expected_error_paths.add(("canonical", alias, "target"))
            observations[oid] = {"tree": tree, "status": ABSENT}
        else:
            observations[oid] = {"tree": tree, "status": PRESENT, "blob": blob(target)}
    seen = set()
    for error in errors:
        require(set(error) == {"type", "path", "message", "locations"},
                "Unexpected GraphQL error shape or metadata")
        locations = error["locations"]
        require(isinstance(locations, list) and len(locations) == 1
                and set(locations[0]) == {"line", "column"}
                and all(type(n) is int and n > 0 for n in locations[0].values()),
                "Invalid field-local error location")
        path = tuple(error["path"])
        require(error["type"] == "NOT_FOUND" and error["message"] == NEGATIVE_MESSAGE
                and path in expected_error_paths and path not in seen, "Unexpected or duplicate GraphQL error")
        seen.add(path)
    require(seen == expected_error_paths, "An explicit null lacks its calibrated field-local error")
    rate = data["rateLimit"]
    require(all(type(rate[k]) is int and rate[k] >= 0 for k in ("remaining", "cost")),
            "Invalid GraphQL rate accounting")
    require(datetime.fromisoformat(rate["resetAt"]).tzinfo is not None, "Invalid rate reset time")
    return observations, rate


def inspect(directory, sha_list, token):
    directory.mkdir()
    req = json.dumps(request(sha_list), separators=(",", ":")).encode()
    (directory / "request.json").write_bytes(req)
    receipt = {"started_utc": now(), "heads": sha_list, "request_sha256": sha256(req).hexdigest(),
               "status": "unknown", "query_attempts": 0}
    write_json(directory / "receipt.json", receipt)
    conn = HTTPSConnection("api.github.com", timeout=45)
    try:
        receipt["query_attempts"] = 1
        conn.request("POST", "/graphql", body=req, headers={"Authorization": "Bearer " + token,
                     "Content-Type": "application/json", "Accept": "application/json",
                     "User-Agent": "math-work-immutable-head-presence"})
        response = conn.getresponse()
        receipt["http_status"] = response.status
        headers = {k.lower(): v for k, v in response.getheaders()
                   if k.lower() in {"date", "retry-after", "x-github-request-id", "x-ratelimit-remaining",
                                    "x-ratelimit-limit", "x-ratelimit-reset", "x-ratelimit-resource"}}
        receipt["response_headers"] = headers
        raw = response.read()
        (directory / "response.raw").write_bytes(raw)
        receipt["response_sha256"] = sha256(raw).hexdigest()
        require(response.status == 200 and "retry-after" not in headers, f"HTTP {response.status} or backoff directive")
        observations, rate = classify(json.loads(raw), sha_list)
        if "x-ratelimit-remaining" in headers:
            require(headers["x-ratelimit-remaining"].isdigit(), "Invalid rate-limit header")
            # Concurrent consumers can change the remaining budget. Honor the
            # smaller reading before another query and retain both observations.
            rate = {**rate, "header_remaining": int(headers["x-ratelimit-remaining"])}
        receipt.update(status="classified", rate_limit=rate, observations=observations)
        return observations, rate
    finally:
        conn.close()
        receipt["finished_utc"] = now()
        write_json(directory / "receipt.json", receipt)
