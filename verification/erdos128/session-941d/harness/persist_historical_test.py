"""Focused offline tests for the archival writer. No network or real repository writes."""
import copy
import hashlib
import json
import sys
import types
import unittest


def load_writer(source):
    module = types.ModuleType("persist_historical_under_test")
    sys.modules[module.__name__] = module
    exec(compile(source, "persist_historical.py", "exec"), module.__dict__)
    return module


class State:
    def __init__(self, w):
        self.w = w
        self.head = "1" * 40
        self.root_tree = "a" * 40
        self.entries = {}
        self.blobs = {}
        self.trees = {self.root_tree: {}}
        self.commits = {}
        self.events = []
        self.pulls = 0
        self.downloads = []
        self.writes = []
        self.cas_count = 0
        self.on_pull = None
        self.on_cas = None

    def peer(self):
        data = b"concurrent peer progress"
        value = self.w.git_blob_oid(data)
        self.blobs[value] = data
        self.entries["lemmas/OtherSession/Verified.lean"] = {
            "mode": "100644", "type": "blob", "sha": value}
        self.head = "2" * 40
        self.root_tree = "b" * 40
        self.trees[self.root_tree] = copy.deepcopy(self.entries)

    def existing(self, path, data):
        value = self.w.git_blob_oid(data)
        self.blobs[value] = data
        self.entries[path] = {"mode": "100644", "type": "blob", "sha": value}
        self.trees[self.root_tree] = copy.deepcopy(self.entries)


class FakeMirror:
    def __init__(self, state):
        self.s = state

    def pull(self):
        self.s.pulls += 1
        self.s.events.append("pull")
        if self.s.on_pull:
            self.s.on_pull(self.s.pulls)
        return {"head": self.s.head, "tree": self.s.root_tree,
                "entries": copy.deepcopy(self.s.entries)}

    def read(self, entry, size):
        if entry["mode"] != "100644" or entry["type"] != "blob":
            raise self.s.w.Collision("nonregular file")
        data = self.s.blobs[entry["sha"]]
        if len(data) != size:
            raise self.s.w.Collision("size differs")
        return data


class FakeAPI:
    def __init__(self, state, payloads):
        self.s = state
        self.payloads = payloads

    def validate_repository(self):
        self.s.events.append("validate_repository")

    def ref_head(self):
        self.s.events.append("ref_head")
        return self.s.head

    def download(self, artifact):
        self.s.downloads.append(artifact["id"])
        return self.payloads[artifact["path"]]

    def blob(self, data):
        self.s.writes.append("blob")
        value = self.s.w.git_blob_oid(data)
        self.s.blobs[value] = data
        return value

    def tree(self, base, updates):
        self.s.writes.append("tree")
        assert set(updates) <= self.s.w.ALLOWED_PATHS
        entries = copy.deepcopy(self.s.trees[base])
        for path, value in updates.items():
            entries[path] = {"mode": "100644", "type": "blob", "sha": value}
        value = hashlib.sha1(json.dumps(entries, sort_keys=True).encode()).hexdigest()
        self.s.trees[value] = entries
        return value

    def commit(self, parent, tree):
        self.s.writes.append("commit")
        value = hashlib.sha1((parent + tree).encode()).hexdigest()
        self.s.commits[value] = (parent, tree)
        return value

    def cas(self, before, after):
        assert self.s.events[-1] == "pull", "native pull must immediately precede CAS"
        self.s.events.append("cas")
        self.s.writes.append("cas")
        self.s.cas_count += 1
        if self.s.on_cas:
            self.s.on_cas(before, after)
        if self.s.head != before:
            raise self.s.w.RemoteError("beforeOid mismatch")
        parent, tree = self.s.commits[after]
        assert parent == before
        self.s.head = after
        self.s.root_tree = tree
        self.s.entries = copy.deepcopy(self.s.trees[tree])


class Wire:
    def __init__(self, responses):
        self.responses = list(responses)
        self.requests = []

    def request(self, method, url, **kwargs):
        self.requests.append((method, url, kwargs))
        assert self.responses, "unexpected HTTP call"
        return self.responses.pop(0)


def suite_for(w):
    original = copy.deepcopy(w.APPROVED)
    fixture = []
    payloads = {}
    for a in original:
        b = ("ZIP fixture: " + a["name"]).encode()
        q = dict(a, size=len(b), sha256=hashlib.sha256(b).hexdigest())
        fixture.append(q)
        payloads[q["path"]] = b

    class Cases(unittest.TestCase):
        def setUp(self):
            w.APPROVED = copy.deepcopy(fixture)
            self.s = State(w)
            self.mirror = FakeMirror(self.s)
            self.api = FakeAPI(self.s, payloads)

        def tearDown(self):
            w.APPROVED = copy.deepcopy(original)

        def run_writer(self, publish=True, **kwargs):
            return w.persist(self.api, self.mirror, writer_sha256="f" * 64,
                             publish=publish, pause=lambda _: None, **kwargs)

        def test_read_only_preflight_performs_no_remote_mutation(self):
            out = self.run_writer(publish=False)
            self.assertEqual(out["mode"], "read-only-preflight")
            self.assertEqual(len(out["missing_paths"]), 16)
            self.assertEqual(self.s.writes, [])

        def test_initial_publish_is_exact_and_followed_by_readback(self):
            out = self.run_writer()
            self.assertEqual(out["mode"], "persisted")
            self.assertEqual(self.s.cas_count, 1)
            self.assertEqual(self.s.events[-1], "pull")
            self.assertEqual(set(self.s.entries), w.ALLOWED_PATHS)
            for path, data in payloads.items():
                self.assertEqual(self.s.blobs[self.s.entries[path]["sha"]], data)

        def test_completed_archive_is_idempotent_without_artifact_download(self):
            self.run_writer()
            self.s.downloads.clear()
            self.s.writes.clear()
            out = self.run_writer()
            self.assertEqual(out["mode"], "already-identical")
            self.assertEqual(self.s.downloads, [])
            self.assertEqual(self.s.writes, [])

        def test_partial_identical_archive_resumes_only_missing_paths(self):
            for path in list(payloads)[:7]:
                self.s.existing(path, payloads[path])
            self.run_writer()
            self.assertEqual(len(self.s.downloads), 7)
            self.assertEqual(self.s.writes.count("blob"), 9)

        def test_existing_different_archive_fails_before_any_remote_write(self):
            path = w.APPROVED[0]["path"]
            self.s.existing(path, b"wrong")
            with self.assertRaises(w.ArchiveError):
                self.run_writer()
            self.assertEqual(self.s.writes, [])

        def test_nonregular_existing_archive_fails_before_any_remote_write(self):
            path = w.APPROVED[0]["path"]
            self.s.existing(path, payloads[path])
            self.s.entries[path]["mode"] = "120000"
            with self.assertRaises(w.Collision):
                self.run_writer()
            self.assertEqual(self.s.writes, [])

        def test_head_advance_before_cas_rebases_and_preserves_peer(self):
            def on_pull(count):
                if count == 3:
                    self.s.peer()
            self.s.on_pull = on_pull
            out = self.run_writer()
            self.assertEqual(out["parent"], "2" * 40)
            self.assertEqual(self.s.cas_count, 1)
            self.assertIn("lemmas/OtherSession/Verified.lean", self.s.entries)

        def test_cas_race_retries_on_peer_head(self):
            def race(before, after):
                if self.s.cas_count == 1:
                    self.s.peer()
                    raise w.RemoteError("beforeOid mismatch")
            self.s.on_cas = race
            out = self.run_writer()
            self.assertEqual(out["parent"], "2" * 40)
            self.assertEqual(self.s.cas_count, 2)
            self.assertIn("lemmas/OtherSession/Verified.lean", self.s.entries)

        def test_http_502_after_success_is_read_back_without_duplicate_commit(self):
            original_cas = self.api.cas
            def uncertain(before, after):
                original_cas(before, after)
                raise w.RemoteError("HTTP 502")
            self.api.cas = uncertain
            out = self.run_writer()
            self.assertEqual(out["mode"], "present-after-cas-error")
            self.assertEqual(self.s.cas_count, 1)
            self.assertEqual(self.s.writes.count("commit"), 1)

        def test_permission_failure_is_reported_without_retry_or_force(self):
            def denied(before, after):
                raise w.RemoteError("Resource not accessible by integration")
            self.s.on_cas = denied
            with self.assertRaisesRegex(w.RemoteError, "not accessible"):
                self.run_writer()
            self.assertEqual(self.s.cas_count, 1)

        def test_concurrent_collision_aborts_before_branch_update(self):
            def collide(count):
                if count == 3:
                    path = w.APPROVED[0]["path"]
                    self.s.existing(path, b"peer collision")
                    self.s.head = "2" * 40
            self.s.on_pull = collide
            with self.assertRaises(w.Collision):
                self.run_writer()
            self.assertEqual(self.s.cas_count, 0)

        def test_existing_different_receipt_aborts_without_overwrite(self):
            self.s.existing(w.RECEIPT_PATH, b"old incompatible receipt")
            with self.assertRaises(w.Collision):
                self.run_writer()
            self.assertEqual(self.s.writes, [])

        def test_graphql_wire_uses_true_expected_head_cas_and_no_force(self):
            wire = Wire([(200, {}, b'{"data":{"updateRefs":{"clientMutationId":"ok"}}}')])
            api = w.GitHub("offline-test-token", wire)
            api.repository_node_id = "R_test"
            api.cas("1" * 40, "3" * 40)
            body = json.loads(wire.requests[0][2]["body"])
            update = body["variables"]["input"]["refUpdates"]
            self.assertEqual(update, [{"name": w.REF, "beforeOid": "1" * 40,
                                      "afterOid": "3" * 40, "force": False}])

        def test_redirect_strips_authorization_and_preserves_zip_bytes(self):
            a = w.APPROVED[0]
            meta = dict(id=a["id"], name=a["name"], size_in_bytes=a["size"],
                        digest="sha256:" + a["sha256"], expired=False,
                        workflow_run={"id": w.HISTORICAL_RUN,
                            "repository_id": w.REPOSITORY_ID,
                            "head_repository_id": w.REPOSITORY_ID,
                            "head_sha": w.HISTORICAL_HEAD})
            signed = "https://productionresultssa1.blob.core.windows.net/a?sig=opaque"
            wire = Wire([(200, {}, json.dumps(meta).encode()),
                         (302, {"Location": signed}, b""),
                         (200, {}, payloads[a["path"]])])
            api = w.GitHub("offline-test-token", wire)
            self.assertEqual(api.download(a), payloads[a["path"]])
            self.assertEqual([r[2]["token"] for r in wire.requests],
                             ["offline-test-token", "offline-test-token", None])
            self.assertEqual(wire.requests[1][2]["accept"], "application/vnd.github+json")
            self.assertEqual(wire.requests[2][2]["accept"], "application/octet-stream")

        def test_api_error_records_only_bounded_status(self):
            a = w.APPROVED[0]
            meta = dict(id=a["id"], name=a["name"], size_in_bytes=a["size"],
                        digest="sha256:" + a["sha256"], expired=False,
                        workflow_run={"id": w.HISTORICAL_RUN,
                            "repository_id": w.REPOSITORY_ID,
                            "head_repository_id": w.REPOSITORY_ID,
                            "head_sha": w.HISTORICAL_HEAD})
            wire = Wire([(200, {}, json.dumps(meta).encode()),
                         (415, {}, b"untrusted diagnostic containing opaque-secret")])
            api = w.GitHub("offline-test-token", wire)
            with self.assertRaisesRegex(w.ArchiveError, "HTTP 415") as got:
                api.download(a)
            self.assertNotIn("opaque-secret", str(got.exception))
            self.assertNotIn("offline-test-token", str(got.exception))

        def test_storage_error_records_status_without_signed_url(self):
            a = w.APPROVED[0]
            meta = dict(id=a["id"], name=a["name"], size_in_bytes=a["size"],
                        digest="sha256:" + a["sha256"], expired=False,
                        workflow_run={"id": w.HISTORICAL_RUN,
                            "repository_id": w.REPOSITORY_ID,
                            "head_repository_id": w.REPOSITORY_ID,
                            "head_sha": w.HISTORICAL_HEAD})
            signed = "https://productionresultssa1.blob.core.windows.net/a?sig=opaque-secret"
            wire = Wire([(200, {}, json.dumps(meta).encode()),
                         (302, {"Location": signed}, b""),
                         (403, {}, b"opaque-secret")])
            api = w.GitHub("offline-test-token", wire)
            with self.assertRaisesRegex(w.ArchiveError, "HTTP 403") as got:
                api.download(a)
            self.assertNotIn("opaque-secret", str(got.exception))
            self.assertNotIn("offline-test-token", str(got.exception))
            self.assertNotIn("https://", str(got.exception))

        def test_unapproved_redirects_are_rejected(self):
            for url in ("http://productionresultssa1.blob.core.windows.net/a",
                        "https://127.0.0.1/a", "https://example.org/a",
                        "https://user:password@x.blob.core.windows.net/a",
                        "https://x.blob.core.windows.net:444/a"):
                with self.subTest(url=url), self.assertRaises(w.ArchiveError):
                    w.safe_storage_url(url)

        def test_bad_zip_size_and_digest_are_rejected(self):
            a = w.APPROVED[0]
            with self.assertRaises(w.ArchiveError):
                w.verify_archive(a, payloads[a["path"]] + b"x")
            with self.assertRaises(w.ArchiveError):
                w.verify_archive(a, b"x" * a["size"])

        def test_tree_edits_outside_owned_whitelist_fail_before_http(self):
            wire = Wire([])
            api = w.GitHub("offline-test-token", wire)
            with self.assertRaises(w.ArchiveError):
                api.tree("a" * 40, {"SWARM_STATE.md": "b" * 40})
            self.assertEqual(wire.requests, [])

        def test_bounded_transport_rejects_oversize_response(self):
            class Response:
                status = 200
                headers = {}
                def __enter__(self): return self
                def __exit__(self, *args): return False
                def read(self, n): return b"x" * n
            class Opener:
                def open(self, req, timeout): return Response()
            transport = w.Transport()
            transport.opener = Opener()
            with self.assertRaises(w.ArchiveError):
                transport.request("GET", "https://x.blob.core.windows.net/a", limit=3)
            self.assertIsNone(w.NoRedirect().redirect_request(
                None, None, 302, None, None, None))

        def test_historical_constants_remain_exact_approved_fourteen(self):
            self.assertEqual(len(original), 14)
            self.assertEqual(sum(a["size"] for a in original), 11812623)
            self.assertEqual({a["id"] for a in original}, {
                16238897685, 16353412566, 16295500984, 16294587603, 16296927678,
                16294532043, 16331484854, 16334437756, 16338080623, 16337135959,
                16347110612, 16344984687, 16350807267, 16349123630})

    return unittest.defaultTestLoader.loadTestsFromTestCase(Cases)


def run_tests(source):
    writer = load_writer(source)
    suite = suite_for(writer)
    names = [test.id().split(".")[-1] for test in suite]
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    if not result.wasSuccessful():
        raise SystemExit(1)
    return {"schema_version": 1, "result": "passed",
            "writer_source_sha256": hashlib.sha256(source.encode()).hexdigest(),
            "tests_run": result.testsRun, "tests": names,
            "network_calls": 0, "real_repository_writes": 0,
            "remote_writer_executed": False,
            "limits": ["HTTP and native Git are mocked in these focused tests.",
                       "This test run performs no hosted workflow activation or execution.",
                       "Complete native Git/HTTP publication for this candidate remains pending."]}


if __name__ == "__main__":
    from pathlib import Path
    source = Path(__file__).with_name("persist_historical.py").read_text()
    print(json.dumps(run_tests(source), indent=2, sort_keys=True))
