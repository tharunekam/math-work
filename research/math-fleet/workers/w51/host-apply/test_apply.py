"""Offline transactions using the actual pinned planner and simulated Git CAS."""
import base64
import datetime as dt
import io
import json
from pathlib import Path
import sys
import unittest

import apply as a


HERE = Path(__file__).resolve().parent
driver_path = HERE.parent / "future-host" / "driver.py"
if not driver_path.is_file():
    driver_path = HERE.parent / "host" / "driver.py"
d = a.load_driver(driver_path)
source = Path(sys.argv.pop(1)).read_bytes()
assert d.git_blob(source) == d.PLANNER
NOW = dt.datetime(2026, 12, 5, 2, 41, tzinfo=dt.UTC)
RUN = "w51-rule30-20261205t0240z"
REQ = "a" * 40


class Ledger:
    def __init__(self):
        self.rows = {"schema_version": 1, "revision": 3, "tasks": {
            d.KEY: {"phase": "work", "generation": 2, "expires_at": None, "run_id": "prior",
                    "checkpoint": None, "opened_at": "2026-12-04T00:00:00Z"},
            "cleanup:other": {"generation": 1, "run_id": "separate", "note": "UTF-8 — retained"}}}
        self.legacy = {"targets": {d.TARGET: {"generation": 5, "lease": None}}}
        self.o = "1"*40
        self.l = "2"*40
        self.versions = {self.o: json.dumps(self.rows, ensure_ascii=False).encode()}
        self.history, self.calls = [], []
        self.effects = []
        self.post_legacy = False

    def head(self, ref):
        return {d.OPERATIONS[0]: self.o, d.LEGACY[0]: self.l, "main": "3"*40}[ref]

    def file(self, path, oid):
        if path == d.OPERATIONS[1]:
            return self.versions[oid]
        if path == d.LEGACY[1] and oid == self.l:
            return json.dumps(self.legacy).encode()
        assert path == "tools/agent_claims.py" and oid == "3"*40
        return source

    def get(self, path):
        assert path == "commits?sha=" + self.o + "&per_page=30"
        return self.history

    def advance(self, raw, title):
        parent = self.o
        self.o = d.git_blob(parent.encode() + raw + title.encode())
        self.versions[self.o] = raw
        self.rows = json.loads(raw)
        self.history.insert(0, {"sha": self.o, "parents": [{"sha": parent}], "commit": {"message": title}})

    def mutate(self, reader, drv, parent, raw, title):
        assert reader is self and drv is d
        self.calls.append(parent)
        if self.effects:
            effect = self.effects.pop(0)
        else:
            effect = "apply"
        if effect == "race":
            self.rows["tasks"]["cleanup:other"]["intervening"] = True
            self.rows["revision"] += 1
            self.advance(json.dumps(self.rows).encode(), "unrelated worker")
        if parent != self.o:
            raise a.GraphError("head_rejected")
        if effect in {"uncertain", "denied"}:
            raise a.GraphError(effect)
        if effect == "stale_without_movement":
            raise a.provider_error(200, {"errors": [{"type": "STALE_DATA"}]})
        assert raw == d.evaluate(self, self.inner, NOW)[1]["content"].encode()
        self.advance(raw, title)
        applied = self.o
        if effect == "lost":
            self.rows["tasks"]["cleanup:other"]["later"] = True
            self.rows["revision"] += 1
            self.advance(json.dumps(self.rows).encode(), "later unrelated worker")
            raise a.GraphError("uncertain")
        if self.post_legacy:
            self.l = "b"*40
            self.legacy["targets"][d.TARGET]["lease"] = {"expires_at": "2026-12-06T00:00:00Z"}
        return applied

    def transact(self, operation="claim", active=True):
        self.inner = {"op": operation, "run_id": RUN}
        if operation != "claim":
            self.inner["generation"] = 3
        return a.apply_request(d, self, {"apply": True, "request": self.inner}, REQ,
                               lambda _: None, mutation=self.mutate, now=lambda: NOW,
                               still_current=lambda: active)


class Tests(unittest.TestCase):
    def test_claim_heartbeat_release(self):
        g = Ledger()
        for op in ("claim", "heartbeat", "release"):
            r = g.transact(op)
            self.assertEqual(r["decision"], "applied")
            self.assertTrue(r["legacy_clear"] and r["current_task_matches"])
            self.assertEqual(g.rows["tasks"][d.KEY]["generation"], 3)
        self.assertIsNone(g.rows["tasks"][d.KEY]["expires_at"])

    def test_cas_conflict_replans_from_latest_state(self):
        g = Ledger()
        g.effects = ["race"]
        r = g.transact()
        self.assertEqual((r["decision"], r["local_attempt"]), ("applied", 2))
        self.assertEqual(len(set(g.calls)), 2)
        self.assertTrue(g.rows["tasks"]["cleanup:other"]["intervening"])

    def test_foreign_claim_blocks(self):
        g = Ledger()
        g.rows["tasks"][d.KEY]["expires_at"] = "2026-12-06T00:00:00Z"
        g.versions[g.o] = json.dumps(g.rows).encode()
        self.assertEqual(g.transact()["decision"], "planner_no_change")
        self.assertFalse(g.calls)

    def test_live_legacy_blocks(self):
        g = Ledger()
        g.legacy["targets"][d.TARGET]["lease"] = {"expires_at": "2026-12-06T00:00:00Z"}
        self.assertEqual(g.transact()["decision"], "planner_no_change")
        self.assertFalse(g.calls)

    def test_continuous_contention_is_bounded(self):
        g = Ledger()
        g.effects = ["race"]*5
        self.assertEqual(g.transact()["decision"], "concurrent_changes")
        self.assertEqual(len(g.calls), 4)
        self.assertEqual(g.rows["tasks"][d.KEY]["generation"], 2)

    def test_lost_response_recovers_exact_parent_commit(self):
        g = Ledger()
        g.effects = ["lost"]
        r = g.transact()
        self.assertEqual(r["decision"], "applied")
        self.assertNotEqual(r["commit"], g.o)
        self.assertEqual(len(g.calls), 1)

    def test_denial_and_unknown_are_never_replayed(self):
        for status in ("denied", "uncertain"):
            g = Ledger()
            g.effects = [status]
            self.assertEqual(g.transact()["decision"], status)
            self.assertEqual(len(g.calls), 1)

    def test_reported_stale_requires_actual_movement(self):
        g = Ledger()
        g.effects = ["stale_without_movement"]
        r = g.transact()
        self.assertEqual((r["decision"], r["observed_head"]), ("uncertain", g.o))
        self.assertEqual(r["provider"]["graphql_code"], "STALE_DATA")
        self.assertEqual(len(g.calls), 1)

    def test_provider_diagnostics_are_sanitized(self):
        secret = "unit-test-sensitive-marker"
        for status, reply, reason, code in [
            (403, {"message": "Forbidden: " + secret}, "denied", None),
            (200, {"errors": [{"type": "UNPROCESSABLE", "message": "Protected branch " + secret}]},
             "denied", "UNPROCESSABLE"),
            (200, {"errors": [{"extensions": {"code": "STALE_DATA"}, "message": secret}]},
             "head_rejected", "STALE_DATA"),
            (200, {"errors": [{"type": "CONFLICT", "message": "Expected branch to point to " + secret}]},
             "head_rejected", "CONFLICT"),
            (200, {"errors": [{"type": secret, "message": "Argument contains " + secret}]},
             "uncertain", "OTHER"),
            (500, {"errors": [{"type": "STALE_DATA", "message": secret}]}, "uncertain", "STALE_DATA"),
            (200, {"errors": [{"type": "STALE_DATA"}, {"type": "FORBIDDEN"}]},
             "denied", "FORBIDDEN,STALE_DATA"),
            (200, {"errors": [{"type": "STALE_DATA"}, {"type": "INTERNAL"}]},
             "uncertain", "INTERNAL,STALE_DATA"),
        ]:
            e = a.provider_error(status, reply)
            self.assertEqual((e.reason, e.provider["http_status"], e.provider["graphql_code"]),
                             (reason, status, code))
            self.assertNotIn(secret.lower(), json.dumps(e.provider).lower())
            self.assertTrue(e.provider["message"])

    def test_post_apply_legacy_overlap_is_reported(self):
        g = Ledger()
        g.post_legacy = True
        r = g.transact()
        self.assertEqual(r["decision"], "applied_then_changed")
        self.assertFalse(r["legacy_clear"])
        self.assertEqual(len(g.calls), 1)

    def test_supersession_and_opt_in(self):
        g = Ledger()
        self.assertEqual(g.transact(active=False)["decision"], "superseded_request")
        self.assertFalse(g.calls)
        for bad in ({"request": g.inner}, {"apply": False, "request": g.inner},
                    {"apply": True, "request": g.inner, "branch": "main"}):
            with self.assertRaises(ValueError):
                a.apply_request(d, g, bad, REQ, lambda _: None, now=lambda: NOW)

    def test_legacy_changes_immediately_before_cas(self):
        g = Ledger()
        changed = False
        def after_evaluation():
            nonlocal changed
            if not changed:
                g.l = "d"*40
                g.legacy["targets"][d.TARGET]["lease"] = {"expires_at": "2026-12-06T00:00:00Z"}
                changed = True
            return True
        result = a.apply_request(d, g, {"apply": True, "request": {"op": "claim", "run_id": RUN}},
                                 REQ, lambda _: None, mutation=g.mutate, now=lambda: NOW,
                                 still_current=after_evaluation)
        self.assertEqual((result["decision"], result["local_attempt"]), ("planner_no_change", 2))
        self.assertFalse(g.calls)

    def test_exact_graphql_wire(self):
        parent, oid, contents = "a"*40, "c"*40, b"original bytes\n"
        class Wire:
            token = "unit-test-placeholder"
            @property
            def opener(self):
                return self
            def open(self, request, timeout):
                assert request.full_url == "https://api.github.com/graphql"
                assert request.method == "POST" and timeout == 25
                data = json.loads(request.data)
                inp = data["variables"]["input"]
                assert inp["expectedHeadOid"] == parent
                assert set(inp) == {"branch", "expectedHeadOid", "message", "fileChanges"}
                assert inp["branch"] == {"repositoryNameWithOwner": d.REPO, "branchName": d.OPERATIONS[0]}
                assert inp["message"] == {"headline": "fixture title"}
                assert inp["fileChanges"] == {"additions": [
                    {"path": d.OPERATIONS[1], "contents": base64.b64encode(contents).decode()}]}
                return io.BytesIO(json.dumps({"data": {"createCommitOnBranch": {
                    "commit": {"oid": oid, "parents": {"nodes": [{"oid": parent}]}}}}}).encode())
        self.assertEqual(a.commit(Wire(), d, parent, contents, "fixture title"), oid)

    def test_large_variable_error_exposes_only_approved_paths(self):
        secret = "private-variable-contents"
        error = {"message": "Variable $input was provided invalid value", "extensions": {
            "value": {"fileChanges": {"additions": [{"contents": secret * 8000}]}},
            "problems": [{"path": ["branch", "refName"], "explanation": "Field is not defined on CommittableBranch"},
                         {"path": [secret], "explanation": secret}]}}
        data = json.dumps({"errors": [error]}).encode()
        self.assertGreater(len(data), 160000)
        parsed = a.read_reply(io.BytesIO(data), 200)
        diagnostic = a.provider_error(200, parsed).provider
        self.assertEqual(diagnostic["input_problems"], ["branch.refName (undefined field)"])
        self.assertNotIn(secret, json.dumps(diagnostic))
        self.assertLess(len(json.dumps(diagnostic)), 300)

    def test_html_and_size_limits(self):
        for status, body, reason in [(403,b"<!DOCTYPE html>private text","denied"),
                                     (200,b"<html>private text","uncertain"),
                                     (200,b"x"*(a.RESPONSE_LIMIT+5),"uncertain")]:
            with self.assertRaises(a.GraphError) as f:
                a.read_reply(io.BytesIO(body), status)
            self.assertEqual(f.exception.reason, reason)
            self.assertEqual(f.exception.provider["http_status"], status)
            self.assertNotIn("private text", json.dumps(f.exception.provider))
            if body.startswith(b"<"):
                self.assertEqual(f.exception.provider["content_type"], "text/html")


if __name__ == "__main__":
    unittest.main()
