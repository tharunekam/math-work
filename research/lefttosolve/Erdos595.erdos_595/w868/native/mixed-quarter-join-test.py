#!/usr/bin/env python3
"""Fail-closed synthetic tests for the mixed-quarter authentication boundary."""
import contextlib
import importlib.util
import io
from pathlib import Path, PurePosixPath
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import zipfile

spec = importlib.util.spec_from_file_location("mixed_join", Path(__file__).with_name("mixed-quarter-join.py"))
j = importlib.util.module_from_spec(spec)
spec.loader.exec_module(j)


class AuthenticationTests(unittest.TestCase):
    def test_zip_digest_and_head(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / "test.zip"
            with zipfile.ZipFile(p, "w") as z:
                z.writestr("shard-q2.tar.gz", b"test")
            pin = dict(run=5, job=6, head="a"*40, attempt=1, artifact=7,
                       zip_sha256=j.sha(p.read_bytes()))
            run = dict(id=5, head_sha=pin["head"], status="completed",
                       conclusion="success", run_attempt=1)
            job = dict(id=6, run_id=5, head_sha=pin["head"],
                       status="completed", conclusion="success")
            rows = {"artifacts":[dict(id=7, expired=False, digest="sha256:"+pin["zip_sha256"],
                                      name="w868-production-four-q2-1")]}
            with patch.object(j, "api", side_effect=[run, job, rows]):
                with j.authenticate_zip(pin, p, "q2") as z:
                    self.assertEqual(z.namelist(), ["shard-q2.tar.gz"])
            with patch.object(j, "api", side_effect=[dict(run, head_sha="b"*40), job, rows]):
                with self.assertRaisesRegex(ValueError, "Producer run not verified"):
                    j.authenticate_zip(pin, p, "q2")
            p.write_bytes(b"tampered bytes")
            with patch.object(j, "api", side_effect=[run, job, rows]):
                with self.assertRaisesRegex(ValueError, "Downloaded ZIP digest mismatch"):
                    j.authenticate_zip(pin, p, "q2")

    def test_source_companions_and_shared_objects(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            s = SimpleNamespace(module_rel=lambda name: PurePosixPath(*name.split(".")),
                                SUFFIXES=(".olean", ".olean.private", ".olean.server", ".ir"),
                                file_sha=lambda p: j.sha(p.read_bytes()))
            checker = SimpleNamespace(source_metadata=lambda src: {"expected_declarations":[]})
            reg = j.Registry(s, checker, root/"project", root/"objects")
            name = "W868Draft.Test"
            source = b"source"
            row = {"sha256": j.sha(source), "expected_declarations":[]}
            objects = {".olean": b"public", ".olean.private": b"private"}
            def rec(data):
                return {"compiled_artifacts":[{"path":"Test"+suffix, "bytes":len(raw),
                                               "sha256":j.sha(raw)}
                                              for suffix,raw in data.items()]}
            with self.assertRaisesRegex(ValueError, "Source changed"):
                reg.install(name, row, b"different source", rec(objects), objects.__getitem__)
            with self.assertRaises(KeyError):
                reg.install(name, row, source, rec(objects), {".olean":b"public"}.__getitem__)
            reg.install(name, row, source, rec(objects), objects.__getitem__)
            reg.rehash()
            changed = dict(objects)
            changed[".olean.private"] = b"modified private companion"
            with self.assertRaisesRegex(ValueError, "Shared compiler object differs"):
                reg.install(name, row, source, rec(changed), changed.__getitem__)
            with self.assertRaisesRegex(ValueError, "Missing public object"):
                reg.install("W868Draft.Test", row, source, rec({".olean.private":b"private"}),
                            objects.__getitem__)

    def test_missing_quarter_is_rejected(self):
        argv = ["mixed-quarter-join.py", "--evidence", ".", "--out", "unused",
                "--wave-pins", "unused.json", "--q0", "q0.zip", "--q1", "q1.zip",
                "--q2", "q2.zip"]
        with patch.object(sys, "argv", argv), contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit) as e:
                j.main()
            self.assertEqual(e.exception.code, 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
