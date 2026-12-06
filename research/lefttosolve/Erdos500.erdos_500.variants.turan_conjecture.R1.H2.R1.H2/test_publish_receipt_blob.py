"""Exercise receipt publication with local files and an intercepted HTTP request."""

import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch


def load(path: Path):
    specification = importlib.util.spec_from_file_location("receipt_publisher", path)
    module = importlib.util.module_from_spec(specification)
    specification.loader.exec_module(module)
    return module


PUBLISHER = load(Path(sys.argv[1]))


class ReceiptPublicationTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.receipt = Path(self.directory.name) / "helper-receipt.json"
        self.output = Path(self.directory.name) / "github-output"
        self.environment = {
            "GITHUB_TOKEN": "unit-test-token",
            "GITHUB_OUTPUT": str(self.output),
        }

    def response(self, value):
        return io.BytesIO(json.dumps(value).encode("utf-8"))

    def test_known_git_object_identity_and_single_read(self):
        self.receipt.write_bytes(b"hello\n")
        expected = "ce013625030ba8dba906f756967f9e9ca394464a"
        read_bytes = Path.read_bytes
        with (
            patch.dict(os.environ, self.environment, clear=True),
            patch.object(Path, "read_bytes", autospec=True, side_effect=read_bytes) as read,
            patch.object(PUBLISHER.urllib.request, "urlopen",
                         return_value=self.response({"sha": expected})) as request,
        ):
            self.assertEqual(PUBLISHER.publish(self.receipt), expected)
        read.assert_called_once_with(self.receipt)
        self.assertEqual(self.output.read_bytes(), f"blob_oid={expected}\n".encode("ascii"))
        arguments, keywords = request.call_args
        self.assertEqual(keywords, {"timeout": 60})
        self.assertEqual(arguments[0].full_url, PUBLISHER.BLOB_URL)
        self.assertEqual(arguments[0].get_method(), "POST")
        self.assertEqual(arguments[0].get_header("Authorization"), "Bearer unit-test-token")
        self.assertEqual(json.loads(arguments[0].data), {
            "content": "aGVsbG8K", "encoding": "base64",
        })

    def test_failed_unicode_receipt_is_published_byte_for_byte(self):
        content = '{"passed":false,"diagnostic":"ℝ ✝ ≤"}\r\n'.encode("utf-8")
        self.receipt.write_bytes(content)
        expected = hashlib.sha1(
            b"blob " + str(len(content)).encode("ascii") + b"\0" + content
        ).hexdigest()
        self.output.write_bytes(b"earlier=value\n")
        with (
            patch.dict(os.environ, self.environment, clear=True),
            patch.object(PUBLISHER.urllib.request, "urlopen",
                         return_value=self.response({"sha": expected})) as request,
        ):
            self.assertEqual(PUBLISHER.publish(self.receipt), expected)
        import base64
        self.assertEqual(
            base64.b64decode(json.loads(request.call_args.args[0].data)["content"]),
            content,
        )
        self.assertEqual(
            self.output.read_bytes(),
            f"earlier=value\nblob_oid={expected}\n".encode("ascii"),
        )

    def test_missing_receipt_needs_no_token_or_request(self):
        with (
            patch.dict(os.environ, {}, clear=True),
            patch.object(PUBLISHER.urllib.request, "urlopen") as request,
        ):
            self.assertIsNone(PUBLISHER.publish(self.receipt))
        request.assert_not_called()
        self.assertFalse(self.output.exists())

    def test_wrong_or_missing_remote_identity_has_no_output(self):
        self.receipt.write_bytes(b"hello\n")
        for response in ({"sha": "0" * 40}, {}, None, []):
            with (
                self.subTest(response=response),
                patch.dict(os.environ, self.environment, clear=True),
                patch.object(PUBLISHER.urllib.request, "urlopen",
                             return_value=self.response(response)),
                self.assertRaisesRegex(RuntimeError, "unexpected receipt blob identity"),
            ):
                PUBLISHER.publish(self.receipt)
            self.assertFalse(self.output.exists())

    def test_missing_environment_prevents_network_access(self):
        self.receipt.write_bytes(b"hello\n")
        for missing in ("GITHUB_TOKEN", "GITHUB_OUTPUT"):
            environment = {k: v for k, v in self.environment.items() if k != missing}
            with (
                self.subTest(missing=missing),
                patch.dict(os.environ, environment, clear=True),
                patch.object(PUBLISHER.urllib.request, "urlopen") as request,
                self.assertRaisesRegex(RuntimeError, "are required"),
            ):
                PUBLISHER.publish(self.receipt)
            request.assert_not_called()
            self.assertFalse(self.output.exists())

    def test_transport_failure_propagates_without_success_output(self):
        self.receipt.write_bytes(b"hello\n")
        with (
            patch.dict(os.environ, self.environment, clear=True),
            patch.object(PUBLISHER.urllib.request, "urlopen",
                         side_effect=TimeoutError("fixture timeout")),
            self.assertRaises(TimeoutError),
        ):
            PUBLISHER.publish(self.receipt)
        self.assertFalse(self.output.exists())


if __name__ == "__main__":
    unittest.main(argv=[sys.argv[0]], verbosity=2)
