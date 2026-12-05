"""Offline preflight. Supply the exact reviewed agent_claims.py as the sole argument."""
import copy
import base64
from contextlib import redirect_stdout
import datetime as dt
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import sys
import tempfile
from unittest.mock import patch

base = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("future_driver", base / "driver.py")
d = importlib.util.module_from_spec(spec)
spec.loader.exec_module(d)
source = Path(sys.argv[1]).read_bytes()
assert d.git_blob(source) == d.PLANNER
assert d.LEGACY == ("math-fleet-control", "research/math-fleet/CONTROL.json")
workflow = base / "w51-successor-proposal.yml"
if not workflow.is_file():
    workflow = base.parents[4] / ".github/workflows/w51-successor-proposal.yml"
assert hashlib.sha256((base / "driver.py").read_bytes()).hexdigest() in workflow.read_text()
now = dt.datetime(2026, 12, 4, 22, 2, 11, tzinfo=dt.UTC)
run = "w51-rule30-20261204t220000z"
past = "2026-12-04T21:59:59Z"
future = "2026-12-04T23:00:00Z"
prior = {"generation": 4, "run_id": "interactive-w51-old", "phase": "work", "expires_at": None,
         "checkpoint": {"commit": "d" * 40, "path": "research/checked.md"}, "opened_at": past}
state = {"schema_version": 1, "revision": 27, "tasks": {d.KEY: prior,
         "cleanup:unrelated": {"generation": 1, "run_id": "other-owner", "expires_at": future,
                               "phase": "work", "opened_at": past, "checkpoint": None,
                               "reason": "Unicode control — preserved. " * 50}}}


class Fixture:
    def __init__(self, changed=None, legacy=None, drift=None, planner=source):
        self.rows = copy.deepcopy(state)
        if changed:
            changed(self.rows)
        self.legacy = {"targets": {d.TARGET: legacy or {}}}
        self.reads = []
        self.drift = drift
        self.planner = planner

    def head(self, name):
        self.reads.append(name)
        return ("9" if self.drift == name and self.reads.count(name) > 1 else
                {"agent-operations": "1", "math-fleet-control": "2", "main": "3"}[name]) * 40

    def file(self, path, head):
        keys = {"research/agent-operations/CONTROL.json": ("1" * 40, json.dumps(self.rows).encode()),
                "research/math-fleet/CONTROL.json": ("2" * 40, json.dumps(self.legacy).encode()),
                "tools/agent_claims.py": ("3" * 40, self.planner)}
        expect, data = keys[path]
        assert head == expect
        return data


names = ["live-legacy-branch-and-control-path-literals"]


def check(name, fixture, decision, status=None, identity=run):
    receipt, proposal = d.evaluate(fixture, {"run_id": identity}, now)
    assert receipt["decision"] == decision, (name, receipt)
    if status:
        assert receipt["planner_status"] == status
    if decision == "planner_no_change":
        assert receipt["original_no_change"]["status"] == status
        assert receipt["original_no_change"]["changed"] is False
    if decision == "proposal_only":
        assert proposal["changed"] and proposal["generation"] == 5 and proposal["run_id"] == run
        assert proposal["checkpoint"] == prior["checkpoint"] and proposal["revision"] == 28
        expected = copy.deepcopy(fixture.rows)
        expected["revision"] = 28
        expected["tasks"][d.KEY].update(generation=5, run_id=run, expires_at="2026-12-04T23:32:11Z")
        assert json.loads(proposal["content"]) == expected
    else:
        assert proposal is None and "new_blob" not in receipt
    names.append(name)


def row(**kwargs):
    return lambda rows: rows["tasks"][d.KEY].update(kwargs)


check("released-existing-only", Fixture(), "proposal_only", "claim")
check("expired-existing", Fixture(row(expires_at=past)), "proposal_only", "claim")
check("current-owner-live", Fixture(row(expires_at=future)), "planner_no_change", "busy")
check("live-legacy-lease", Fixture(legacy={"lease": {"expires_at": future}}), "planner_no_change", "legacy_owned")
check("legacy-publish-intent", Fixture(legacy={"publish_intent": {"state": "authorized"}}), "planner_no_change", "legacy_owned")
check("legacy-accepted", Fixture(legacy={"record": {"stage": "accepted"}}), "planner_no_change", "legacy_accepted")
for phase in ("blocked", "complete", "submitted", "ready"):
    check("phase-" + phase, Fixture(row(phase=phase)), "task_not_in_research")
check("missing-existing-task", Fixture(lambda s: s["tasks"].pop(d.KEY)), "existing_task_missing")
for gen in (0, -1, True):
    check("refuse-predecessor-generation-" + str(gen), Fixture(row(generation=gen)),
          "invalid_predecessor_generation")
check("reused-target-identity", Fixture(row(run_id=run)), "identity_already_recorded")
check("reused-other-identity", Fixture(lambda s: s["tasks"]["cleanup:unrelated"].update(run_id=run)),
      "identity_already_recorded")
check("operations-head-advanced", Fixture(drift=d.OPERATIONS[0]), "snapshot_moved", "claim")
check("legacy-head-advanced", Fixture(drift=d.LEGACY[0]), "snapshot_moved", "claim")

for name, identity in (("interactive-identity", "interactive-w51-old"),
                       ("future-start", "w51-rule30-20261204t220212z"),
                       ("nonexistent-date", "w51-rule30-20261131t220000z")):
    try:
        d.evaluate(Fixture(), {"run_id": identity}, now)
    except ValueError:
        names.append(name)
    else:
        raise AssertionError(name)

try:
    d.evaluate(Fixture(planner=source + b"# drift"), {"run_id": run}, now)
except ValueError:
    names.append("original-planner-byte-drift")
else:
    raise AssertionError("modified planner")

real_run = d.subprocess.run
def checked_env(command, **kwargs):
    assert kwargs["env"] == {} and command[:2] == [sys.executable, "-I"]
    assert kwargs["stdin"] is d.subprocess.DEVNULL
    return real_run(command, **kwargs)

with patch.object(d.subprocess, "run", side_effect=checked_env):
    check("original-child-empty-environment", Fixture(), "proposal_only", "claim")

class Clock(dt.datetime):
    @classmethod
    def now(cls, zone):
        assert zone == dt.UTC
        return now


class RequestFixture(Fixture):
    def file(self, path, head):
        if path == d.HOST + "/request.json":
            assert head == "5" * 40
            return json.dumps({"run_id": run}).encode()
        return super().file(path, head)


for event in ("push", "workflow_dispatch"):
    with tempfile.TemporaryDirectory() as root:
        values = {"GITHUB_REPOSITORY": d.REPO, "GITHUB_REF": "refs/heads/" + d.BRANCH,
                  "GITHUB_EVENT_NAME": event, "GITHUB_SHA": "5" * 40, "GITHUB_TOKEN": "fake",
                  "REQUEST_JSON": json.dumps({"run_id": run}) if event == "workflow_dispatch" else "",
                  "RUNNER_TEMP": root}
        printed = io.StringIO()
        with patch.dict(os.environ, values, clear=True), patch.object(d.dt, "datetime", Clock), \
             patch.object(d, "PublicRepoReader", return_value=RequestFixture()), redirect_stdout(printed):
            d.main()
        directory = Path(root) / "w51-successor-proposal"
        data = (directory / "proposal.json").read_bytes()
        receipt = json.loads((directory / "receipt.json").read_bytes())
        assert hashlib.sha256(data).hexdigest() == receipt["proposal_sha256"]
        assert d.git_blob(json.loads(data)["content"].encode()) == receipt["new_blob"]
        assert receipt["decision"] == "proposal_only"
        names.append("artifact-" + event)
        lines = printed.getvalue().splitlines()
        assert json.loads(lines[0]) == receipt
        marker, digest, length, chunks = lines[1].split()
        assert marker == "W51_SUCCESSOR_BEGIN" and digest == receipt["proposal_sha256"]
        assert int(length) == len(data) and 2 <= int(chunks) == len(lines) - 3
        recovered = bytearray()
        for i, line in enumerate(lines[2:-1], 1):
            marker, seq, encoded = line.split()
            assert marker == "W51_SUCCESSOR_CHUNK" and int(seq) == i
            recovered.extend(base64.b64decode(encoded, validate=True))
        assert lines[-1] == "W51_SUCCESSOR_END " + digest
        assert recovered == data and hashlib.sha256(recovered).hexdigest() == digest
        names.append("recover-exact-multichunk-log-" + event)

checkpoint = {"commit": "b" * 40, "path": "research/math-fleet/workers/w51/runs/demo/README.md"}


class MaintenanceFixture(Fixture):
    def file(self, path, head):
        if path == checkpoint["path"] and head == checkpoint["commit"]:
            return b"fixture W51 checkpoint"
        return super().file(path, head)


old_id = "w51-rule30-20261204t190000z"
live = dict(run_id=old_id, generation=5, expires_at=future)


def maintenance(op, with_checkpoint=False, fixture=None, request_updates=None, decision="proposal_only"):
    fixture = fixture or MaintenanceFixture(row(**live))
    request = {"run_id": old_id, "op": op, "generation": 5}
    if with_checkpoint:
        request["checkpoint"] = checkpoint
    if request_updates:
        request.update(request_updates)
    receipt, proposal = d.evaluate(fixture, request, now)
    assert receipt["decision"] == decision, receipt
    if decision != "proposal_only":
        assert proposal is None
        return receipt
    expected = copy.deepcopy(fixture.rows)
    expected["revision"] += 1
    expected["tasks"][d.KEY]["expires_at"] = "2026-12-04T23:32:11Z" if op == "heartbeat" else None
    if with_checkpoint:
        expected["tasks"][d.KEY]["checkpoint"] = checkpoint
        assert receipt["checkpoint_blob"] == d.git_blob(b"fixture W51 checkpoint")
    assert proposal["status"] == op and proposal["generation"] == 5 and proposal["run_id"] == old_id
    assert json.loads(proposal["content"]) == expected
    return receipt


for op in ("heartbeat", "release"):
    for with_checkpoint in (False, True):
        maintenance(op, with_checkpoint)
        names.append(f"owned-{op}-" + ("verified-checkpoint" if with_checkpoint else "preserve-checkpoint"))
    for label, changes in (
        ("foreign-owner", {"run_id": run}), ("stale-generation", {"generation": 6}),
        ("expired", {"expires_at": past}), ("released", {"expires_at": None})):
        maintenance(op, fixture=MaintenanceFixture(row(**(live | changes))),
                    decision="successor_does_not_hold_live_generation")
        names.append(f"{op}-reject-{label}")
    original_no_change = maintenance(op, fixture=MaintenanceFixture(row(**live),
                                     legacy={"publish_intent": {"state": "authorized"}}),
                                     decision="planner_no_change")
    assert original_no_change["original_no_change"]["status"] == "legacy_owned"
    names.append(f"{op}-legacy-intent")
    maintenance(op, fixture=MaintenanceFixture(row(**live), drift="math-fleet-control"),
                decision="snapshot_moved")
    names.append(f"{op}-legacy-head-moved")
for label, changed in (
        ("nonpositive-generation", {"generation": 0}), ("fake-timestamp", {"now": past}),
        ("forged-content", {"content": "new"}), ("wrong-track", {"track": "cleanup"}),
        ("different-task", {"task": "another"}), ("operator-escalation", {"op": "complete"}),
        ("reserved-identity", {"run_id": "interactive-w51-old"}),
        ("live-ref-checkpoint", {"checkpoint": checkpoint | {"commit": "main"}}),
        ("foreign-checkpoint", {"checkpoint": checkpoint | {"path": "research/math-fleet/workers/w07/file"}}),
        ("traversal-checkpoint", {"checkpoint": checkpoint | {"path": "research/math-fleet/workers/w51/../w07/file"}})):
    try:
        maintenance("release", request_updates=changed)
    except ValueError:
        names.append(label)
    else:
        raise AssertionError(label)
try:
    maintenance("release", request_updates={"checkpoint": checkpoint | {"commit": "c" * 40}})
except KeyError:
    names.append("nonexistent-pinned-checkpoint")
else:
    raise AssertionError("unverified checkpoint")

# Replanning changes the request and receipt only. The exact action passed to the
# original program is inspected for all three operations, independent of its output.
for operation in ("claim", "heartbeat", "release"):
    request = {"run_id": run} if operation == "claim" else {"op": operation, "run_id": old_id, "generation": 5}
    fixture = Fixture() if operation == "claim" else MaintenanceFixture(row(**live))
    with patch.object(d, "original", wraps=d.original) as planner:
        r1, p1 = d.evaluate(fixture, request, now)
        r2, p2 = d.evaluate(fixture, request | {"attempt": 2}, now)
        a1, a2 = (call.args[3] for call in planner.call_args_list)
    assert a1 == a2 and "attempt" not in a1 and a1["run_id"] == request["run_id"]
    assert r1["attempt"] == 1 and r2["attempt"] == 2 and p1 == p2 and p1["changed"] is True
    names.append("same-identity-replan-attempt-" + operation)

for value in (0, -1, True, 1.5, "2", 2147483648):
    try:
        d.evaluate(Fixture(), {"run_id": run, "attempt": value}, now)
    except ValueError:
        names.append("reject-attempt-" + repr(value))
    else:
        raise AssertionError(value)

for identity in ("w51-rule30-20261204t2200z", "w51-rule30-20261204t210211z"):
    receipt, proposal = d.evaluate(Fixture(), {"run_id": identity}, now)
    assert proposal["run_id"] == identity and receipt["decision"] == "proposal_only"
    names.append("exact-caller-identity-" + identity)

print(json.dumps({"cases": len(names), "passed": names, "planner_blob": d.PLANNER,
                  "planner_sha256": d.PLANNER_SHA256, "network_calls": 0}, indent=2))
