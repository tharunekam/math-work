"""Exercise the rejected-aggregate observer with real Lean 4.33.1 output and damaged streams."""

import argparse
import copy
from contextlib import redirect_stdout
import io
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch
from zipfile import ZipFile

PREFIX = b"""import Init
namespace W863Fixture
theorem yes : True := True.intro
axiom custom : False
theorem viaCustom : False := custom
theorem admitted : False := by sorry
theorem rejected : False := by exact True.intro
end W863Fixture
"""
NAMES = ["W863Fixture." + n for n in ("yes", "viaCustom", "admitted", "rejected", "unknown")]


class Observations(unittest.TestCase):
    def setUp(self):
        self.rows = copy.deepcopy(RAW_ROWS)
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.file = (Path(self.tmp.name) / "Rejected.lean").resolve()
        self.file.write_bytes(IMAGE)
        for row in self.rows:
            self.assertEqual(row["fileName"], NATIVE_PATH)
            row["fileName"] = str(self.file)

    def observe(self, *, status=1, raw=None, stderr=b""):
        if raw is None:
            raw = b"".join(json.dumps(row).encode() + b"\n" for row in self.rows)
        return MOD.observe(self.file, IMAGE, ENTRIES, {7: ["W863Fixture", 7]}, raw, stderr, status)

    def target(self, index=0):
        return next(row for row in self.rows if row["pos"]["line"] == ENTRIES[index]["line"])

    def count(self, report):
        return report["counts"].get("standard_axioms_reported", 0)

    def test_real_native_cases(self):
        r = self.observe()
        self.assertFalse(r["stream_issues"])
        self.assertEqual(self.count(r), 1)
        self.assertEqual([o["axioms"] for o in r["observations"]],
                         [[], ["W863Fixture.custom"], ["sorryAx"], ["sorryAx"], None])
        self.assertEqual(r["end_control"]["axioms"], [])
        self.assertIn(["W863Fixture", 7], [[m["worker_origin"]["module"], m["worker_origin"]["worker_line"]]
                      for m in r["message_locations"] if m["worker_origin"]])

    def test_locations_and_identity(self):
        for prop, value in (("fileName", "another.lean"), ("pos", {"line": 1, "column": 0}),
                            ("pos", {"line": ENTRIES[0]["line"], "column": 1}),
                            ("endPos", {"line": ENTRIES[0]["line"], "column": 7}),
                            ("data", "'W863Fixture.yesExtra' does not depend on any axioms"),
                            ("isSilent", True), ("severity", "warning")):
            with self.subTest(prop=prop, value=value):
                row = self.target()
                previous = row[prop]
                row[prop] = value
                self.assertEqual(self.count(self.observe()), 0)
                row[prop] = previous

    def test_missing_duplicate_and_out_of_module_copy(self):
        row = self.target()
        self.rows.remove(row)
        self.assertEqual(self.count(self.observe()), 0)
        self.rows[-1:-1] = [row, copy.deepcopy(row)]
        self.assertEqual(self.count(self.observe()), 0)
        self.rows[-2]["pos"] = {"line": 4, "column": 0}
        self.assertEqual(self.count(self.observe()), 1)

    def test_native_list_grammar(self):
        row = self.target()
        for suffix, acceptable in [
            ("[Classical.choice,\n propext, Quot.sound]", True), ("[propext,]", False),
            ("[propext, propext]", False), ("[propext", False), ("[propext] trailing", False),
            ("[propext, sorryAx]", False), ("[custom, Classical.choice]", False), ("[]", False)
        ]:
            with self.subTest(suffix=suffix):
                row["data"] = f"'{NAMES[0]}' depends on axioms: " + suffix
                self.assertEqual(self.count(self.observe()), int(acceptable))

    def test_tail_control_and_bytes(self):
        self.rows.pop()
        self.assertEqual(self.count(self.observe()), 0)
        raw = b'{"severity":"information","severity":"error"}\n'
        self.assertTrue(self.observe(raw=raw)["stream_issues"])
        raw = b"".join(json.dumps(row).encode() + b"\n" for row in self.rows)
        self.assertIn("unterminated JSON line", self.observe(raw=raw + b'{"d')["stream_issues"])
        self.assertTrue(self.observe(raw=raw + b"\xff\n")["stream_issues"])

    def test_out_of_order_control_and_clean_exit(self):
        self.rows.append(self.rows.pop(0))
        self.assertEqual(self.count(self.observe()), 0)
        self.rows = [r for r in self.rows if r["severity"] != "error" and r["pos"]["line"] >= ENTRIES[0]["line"]]
        self.assertEqual(self.count(self.observe(status=0)), 1)
        self.assertEqual(self.count(self.observe(status=1)), 0)

    def test_process_and_file_integrity(self):
        for status in (0, 2, 124, 137, -9):
            with self.subTest(status=status):
                self.assertEqual(self.count(self.observe(status=status)), 0)
        self.assertEqual(self.count(self.observe(stderr=b"driver crashed\n")), 0)
        self.file.write_bytes(IMAGE.replace(b"True.intro", b"False.elim", 1))
        self.assertEqual(self.count(self.observe()), 0)

    def test_redeclaration(self):
        row = copy.deepcopy(self.rows[0])
        row.update(severity="error", data="failed to add declaration 'W863Fixture.yes': already declared")
        self.rows.insert(0, row)
        self.assertEqual(self.count(self.observe()), 0)
        row["data"] = "unexpected entity already declared"
        self.assertTrue(self.observe()["stream_issues"])

    def test_manifest_and_prefix(self):
        self.assertEqual(IMAGE[:len(PREFIX)], PREFIX)
        self.assertEqual(IMAGE.splitlines()[ENTRIES[0]["line"]-1], b"#print axioms W863Fixture.yes")
        for names in (NAMES + NAMES[:1], ["name\n#print axioms True.intro"], []):
            with self.assertRaises(ValueError):
                MOD.make_footer(PREFIX, ["W863Fixture"], {"W863Fixture": names})
        with self.assertRaises(ValueError):
            MOD.make_footer(PREFIX.rstrip(b"\n"), ["W863Fixture"], {"W863Fixture": NAMES})



def historical(archive, worker_repo, upstream_repo):
    """Exercise run end to end. Only the diagnostic compiler subprocess is substituted."""
    expected_zip = "e5d6197afc389ca770eedf4d31e9e3fe33be3cc299b468262aea5401a9e8f73e"
    assert MOD.sha(archive.read_bytes()) == expected_zip
    a = MOD.load_assembler()
    with tempfile.TemporaryDirectory() as tmp, ZipFile(archive) as z:
        temp = Path(tmp)
        checkout, out = temp / "upstream", temp / "results"
        out.mkdir()
        for filename in ("assembly.json", "verdict.json", "receipt.json"):
            (out / filename).write_bytes(z.read(filename))
        snapshot = json.loads(z.read("assembly.json"))
        receipt = json.loads(z.read("receipt.json"))
        assert snapshot["stock_lint"]["ok"] is True and receipt["exit_code"] == 1
        base, event = snapshot["upstream"], snapshot["worker"]
        assert base == "0281fef4f7e05d7174d6a5e12872b1117cc1d402"
        assert event == "caf1f128884f757de5cfb2dbcd73fc46db67bd46"
        subprocess.run(["git", "init", "-q", str(checkout)], check=True)
        objects = subprocess.check_output(
            ["git", "-C", str(upstream_repo), "rev-parse", "--path-format=absolute", "--git-path", "objects"],
            text=True).strip()
        (checkout / ".git/objects/info/alternates").write_text(objects + "\n", encoding="utf-8")
        w = a.Snapshot(worker_repo, event)
        proof, reconstructed = a.assemble(w, a.Snapshot(checkout, base))
        assert type(reconstructed["r1_lemmas"]) is tuple and type(snapshot["r1_lemmas"]) is list
        assert MOD.sha(proof) == receipt["proof_sha256"]
        canonical = checkout / a.PROOF
        canonical.parent.mkdir(parents=True)
        canonical.write_bytes(proof)
        manifest = json.loads(w.read(a.BASE + "/modules.json"))
        names = [n for m in snapshot["modules"] for n in manifest[m]]
        image, entries = MOD.make_footer(proof, snapshot["modules"], manifest)
        assert len(snapshot["modules"]) == 81 and len(names) == 767 and len(set(names)) == 767
        assert names == [e["name"] for e in entries[:-1]]
        assert entries[0]["line"] == 9581 and entries[-1]["line"] == 10348
        old_messages = [json.loads(line) for line in z.read("diagnostics.jsonl").splitlines()]
        real_run = subprocess.run
        commands = []

        def compiler(args, **kwargs):
            if args[0] != "timeout":
                return real_run(args, **kwargs)
            commands.append(args)
            file = out / "W863RejectedDiagnostics.lean"
            assert args == ["timeout", "--kill-after=10", "1800", "lake", "env", "lean",
                            "-DautoImplicit=false", "--json", str(file)]
            assert file.read_bytes() == image
            rows = [{**r, "fileName": str(file)} for r in old_messages]
            for entry in (entries[0], entries[-1]):
                rows.append({"caption": "", "data": f"'{entry['name']}' does not depend on any axioms",
                             "severity": "information", "fileName": str(file), "isSilent": False,
                             "pos": {"column": 0, "line": entry["line"]},
                             "endPos": {"column": 6, "line": entry["line"]}})
            kwargs["stdout"].write(b"".join(json.dumps(r).encode() + b"\n" for r in rows))
            return subprocess.CompletedProcess(args=args, returncode=1)

        with patch.object(subprocess, "run", compiler), redirect_stdout(io.StringIO()):
            MOD.run(worker_repo, event, checkout, base, out)
            for key, bad_value in (("exit_code", 0), ("exit_code", True), ("proof_sha256", "0" * 64)):
                changed = {**receipt, key: bad_value}
                (out / "receipt.json").write_text(json.dumps(changed), encoding="utf-8")
                with unittest.TestCase().assertRaisesRegex(ValueError, "rejected stock receipt"):
                    MOD.run(worker_repo, event, checkout, base, out)
            (out / "receipt.json").write_bytes(z.read("receipt.json"))
            wrong = {**snapshot, "r1_lemmas": list(reversed(snapshot["r1_lemmas"]))}
            (out / "assembly.json").write_text(json.dumps(wrong), encoding="utf-8")
            with unittest.TestCase().assertRaisesRegex(ValueError, "assembly receipt mismatch"):
                MOD.run(worker_repo, event, checkout, base, out)
            (out / "assembly.json").write_bytes(z.read("assembly.json"))
        report = json.loads((out / "diagnostic-axioms.json").read_bytes())
        plan = json.loads((out / "diagnostic-plan.json").read_bytes())
        assert len(commands) == 1
        assert plan["commands"] == entries and report["manifest"] == w.inputs[a.BASE + "/modules.json"]
        assert report["counts"] == {"standard_axioms_reported": 1, "unverified": 766}
        assert not report["stream_issues"] and report["generated_sha256"] == MOD.sha(image)
        assert all(m["worker_origin"] for m in report["message_locations"][:len(old_messages)])
        assert (out / "receipt.json").read_bytes() == z.read("receipt.json")
        assert (out / "verdict.json").read_bytes() == z.read("verdict.json")
        assert canonical.read_bytes() == proof
        print(json.dumps({"historical_archive_sha256": expected_zip, "source": event, "upstream": base,
                          "prefix_sha256": MOD.sha(proof), "generated_sha256": MOD.sha(image),
                          "module_count": len(snapshot["modules"]), "expected_names": len(names),
                          "original_messages_mapped": len(old_messages), "first_command_line": entries[0]["line"],
                          "last_control_line": entries[-1]["line"], "compiler": "controlled subprocess fixture",
                          "accepted_historical_binding": True, "negative_binding_cases": 4}))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("observer", type=Path)
    group = cli.add_mutually_exclusive_group(required=True)
    group.add_argument("--lean", type=Path, help="pinned Lean executable")
    group.add_argument("--replay", type=Path, help="directory holding genuine Rejected.lean and native-real streams")
    group.add_argument("--stock-archive", type=Path, help="exact run 47698757241 ZIP")
    cli.add_argument("--worker-git", type=Path)
    cli.add_argument("--upstream-git", type=Path)
    args = cli.parse_args()
    spec = importlib.util.spec_from_file_location("diagnostic_axioms", args.observer)
    MOD = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(MOD)
    if args.stock_archive:
        if not (args.worker_git and args.upstream_git):
            cli.error("historical integration needs both Git repositories")
        historical(args.stock_archive, args.worker_git, args.upstream_git)
        raise SystemExit(0)
    IMAGE, ENTRIES = MOD.make_footer(PREFIX, ["W863Fixture"], {"W863Fixture": NAMES})
    with tempfile.TemporaryDirectory() as directory:
        path = ((args.replay or Path(directory)) / "Rejected.lean").resolve()
        if args.lean:
            path.write_bytes(IMAGE)
            real = subprocess.run([str(args.lean), "-j1", "-DautoImplicit=false", "--json", str(path)],
                                  capture_output=True, timeout=180, check=False)
            if real.returncode != 1 or real.stderr:
                raise RuntimeError(f"unexpected Lean process result: {real.returncode}, {real.stderr!r}")
            raw = real.stdout
        else:
            if path.read_bytes() != IMAGE or (args.replay / "native-real.stderr").read_bytes():
                raise ValueError("frozen native fixture input/streams differ")
            raw = (args.replay / "native-real.jsonl").read_bytes()
        NATIVE_PATH = str(path)
        RAW_ROWS = [json.loads(line) for line in raw.splitlines()]
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(Observations)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        print(json.dumps({"tests": result.testsRun, "successful": result.wasSuccessful(),
                          "native_rows": len(RAW_ROWS), "source_sha256": MOD.sha(IMAGE),
                          "native_stdout_sha256": MOD.sha(raw)}))
        raise SystemExit(0 if result.wasSuccessful() else 1)
