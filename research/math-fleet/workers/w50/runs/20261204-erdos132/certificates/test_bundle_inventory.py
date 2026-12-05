"""Exercise inventory formats emitted by both W50 object producers."""
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from w50_inventory import verify_inventory


class InventoryTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.payload = self.root / "x.olean"
        self.payload.write_bytes(b"checked")
        self.digest = hashlib.sha256(b"checked").hexdigest()
        self.ledger = self.root / "SHA256SUMS"

    def lines(self, *names):
        self.ledger.write_text("".join(f"{self.digest}  {name}\n" for name in names))

    def test_flat_and_find_producers(self):
        for spelling in ("x.olean", "./x.olean"):
            with self.subTest(spelling=spelling):
                self.lines(spelling)
                self.assertEqual(verify_inventory(self.root), 1)

    def test_nested_find_producer(self):
        nested = self.root / "OMAStatements"
        nested.mkdir()
        self.payload.rename(nested / "S_erdos_132.olean")
        self.lines("./OMAStatements/S_erdos_132.olean")
        self.assertEqual(verify_inventory(self.root), 1)

    def test_duplicate_spellings(self):
        for names in (("x.olean", "x.olean"), ("x.olean", "./x.olean"),
                      ("./x.olean", "x.olean")):
            with self.subTest(names=names):
                self.lines(*names)
                with self.assertRaises(ValueError):
                    verify_inventory(self.root)

    def test_unexpected_paths(self):
        for spelling in ("../x.olean", "/x.olean", "././x.olean", "tmp/../x.olean",
                         "tmp//x.olean", "SHA256SUMS", "./SHA256SUMS"):
            with self.subTest(spelling=spelling):
                self.lines(spelling)
                with self.assertRaises(ValueError):
                    verify_inventory(self.root)

    def test_malformed_or_empty(self):
        for payload in ("", "bad\n"):
            with self.subTest(payload=payload):
                self.ledger.write_text(payload)
                with self.assertRaises(ValueError):
                    verify_inventory(self.root)

    def test_missing_tampered_extra_or_symlink(self):
        self.lines("x.olean")
        self.payload.unlink()
        with self.assertRaises(ValueError):
            verify_inventory(self.root)
        self.payload.write_bytes(b"corrupt")
        with self.assertRaises(ValueError):
            verify_inventory(self.root)
        self.payload.write_bytes(b"checked")
        extra = self.root / "extra"
        extra.write_bytes(b"unlisted")
        with self.assertRaises(ValueError):
            verify_inventory(self.root)
        extra.unlink()
        extra.symlink_to(self.payload)
        with self.assertRaises(ValueError):
            verify_inventory(self.root)


if __name__ == "__main__":
    unittest.main()
