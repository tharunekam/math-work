"""Run with python3 -IB check_native_headers.py /path/to/native_headers.py."""
import hashlib
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

helper_path = Path(sys.argv.pop(1)).resolve()
spec = importlib.util.spec_from_file_location("native_headers", helper_path)
h = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = h
spec.loader.exec_module(h)


def raw_commit(tree, parents, tag):
    header = b"tree " + tree.encode() + b"\n"
    header += b"".join(b"parent " + p.encode() + b"\n" for p in parents)
    return header + b"author A <a@example.org> 100000 +0000\ncommitter A <a@example.org> 100000 +0000\n\n" + tag.encode() + b"\n"


def hash_commit(raw):
    return hashlib.sha1(b"commit " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


class Native(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name)
        self.git("init", "-q", "--bare", "--object-format=sha1")
        self.tree = self.git("mktree", data=b"")
        self.h = h.GitHeaders(self.repo, max_cached=4)
        self.addCleanup(self.h.close)

    def git(self, *args, data=None):
        return subprocess.run(["git", "-C", str(self.repo), *args], input=data, check=True,
                              capture_output=True).stdout.decode("ascii").strip()

    def commit(self, tag, *parents, tree=None):
        raw = raw_commit(tree or self.tree, parents, tag)
        oid = self.git("hash-object", "-w", "-t", "commit", "--stdin", data=raw)
        self.assertEqual(oid, hash_commit(raw))
        return oid

    def compare(self, base, head, expected):
        result = h.certify(h.build_base(base, self.h), head, self.h)
        self.assertEqual(result.merge_base, expected)
        self.assertEqual(self.git("merge-base", "--all", base, head), expected)
        self.assertEqual(result.ahead, int(self.git("rev-list", "--count", head, "^" + base)))
        self.assertEqual(result.head_tree, self.git("rev-parse", head + "^{tree}"))
        self.assertEqual(result.merge_base_tree, self.git("rev-parse", expected + "^{tree}"))
        return result

    def test_divergent_direct_indirect_and_already_merged(self):
        r = self.commit("r")
        a, b = self.commit("a", r), self.commit("b", r)
        blob = self.git("hash-object", "-w", "--stdin", data=b"one")
        tree = self.git("mktree", data=("100644 blob " + blob + "\tfile\n").encode())
        aa = self.commit("aa", a, tree=tree)
        self.compare(b, aa, r)
        self.compare(a, aa, a)
        self.compare(r, aa, r)
        self.compare(aa, a, a)
        self.compare(aa, aa, aa)
        self.assertEqual(h.certify_linear_tip(r, aa, self.h).ahead, 2)
        self.assertEqual(h.certify_linear_tip(aa, aa, self.h, max_head=0).ahead, 0)
        with self.assertRaises(h.Unavailable):
            h.certify_linear_tip(b, aa, self.h)

    def test_multibranch_and_ambiguous(self):
        r = self.commit("r")
        a, b = self.commit("a", r), self.commit("b", r)
        c, d = self.commit("left merge", a, b), self.commit("right merge", b, a)
        # The fork of r and the fork of a touch different points of the base.
        p, q = self.commit("p", a), self.commit("q", r)
        head = self.commit("divergent merge", p, q)
        result = self.compare(c, head, a)
        self.assertEqual(set(result.frontier), {a, r})
        self.compare(c, self.commit("ordinary two-parent", p, self.commit("p2", a)), a)
        self.assertEqual(set(self.git("merge-base", "--all", c, d).split()), {a, b})
        with self.assertRaisesRegex(h.Unavailable, "multiple incomparable"):
            h.certify(h.build_base(c, self.h), d, self.h)
        with self.assertRaisesRegex(h.Unavailable, "no common"):
            h.certify(h.build_base(c, self.h), self.commit("independent root"), self.h)

    def test_shallow_missing_and_rehydrated(self):
        r = self.commit("r")
        p = self.commit("p", r)
        head = self.commit("head", p)
        base = self.commit("base", r)
        closure = h.build_base(base, self.h)
        (self.repo / "shallow").write_bytes((head + "\n").encode("ascii"))
        self.assertEqual(self.git("rev-list", "--count", head), "1")
        self.assertEqual(h.certify(closure, head, self.h).merge_base, r)
        self.h.close()
        missing = self.repo / "objects" / p[:2] / p[2:]
        data = missing.read_bytes()
        missing.chmod(0o600)
        missing.unlink()
        with h.GitHeaders(self.repo) as fresh:
            with self.assertRaises(h.MissingHeader) as err:
                h.certify(closure, head, fresh)
            self.assertEqual(err.exception.oid, p)
            with self.assertRaises(h.MissingHeader):
                h.build_base(head, fresh)
            missing.write_bytes(data)
            fresh.close()
            self.assertEqual(h.certify(closure, head, fresh).ahead, 2)
        with self.assertRaises(h.Unavailable):
            h.parse_header(head, raw_commit(self.tree, (r,), "tampered"))

    def test_bounds_and_incremental_closure(self):
        r = self.commit("r")
        a, b = self.commit("a", r), self.commit("b", r)
        aa = self.commit("aa", a)
        old = h.build_base(a, self.h)
        self.assertEqual(h.build_base(aa, self.h, previous=old).reachable, frozenset([aa, a, r]))
        self.assertEqual(h.build_base(b, self.h, previous=old).reachable, frozenset([b, r]))
        with self.assertRaises(h.Unavailable):
            h.build_base(aa, self.h, max_commits=2, previous=old)
        with self.assertRaises(h.Unavailable):
            h.certify(old, b, self.h, max_head=0)
        with self.assertRaises(h.Unavailable):
            h.certify_linear_tip(r, aa, self.h, max_head=1)


class Exhaustive(unittest.TestCase):
    def test_ordered_dags_on_five_vertices(self):
        edges = [(i,j) for i in range(5) for j in range(i)]
        class Mem:
            def read(self, key):
                return headers[key]
        for mask in range(1 << len(edges)):
            parents = [[] for _ in range(5)]
            for k, (i,j) in enumerate(edges):
                if mask >> k & 1:
                    parents[i].append(j)
            ancestors, ids, headers = [], [], {}
            for i, ps in enumerate(parents):
                reach = {i}.union(*(ancestors[j] for j in ps))
                ancestors.append(reach)
                raw = raw_commit("0"*40, tuple(ids[j] for j in ps), str(i))
                key = hash_commit(raw)
                ids.append(key)
                headers[key] = h.parse_header(key, raw)
            store = Mem()
            for b in range(5):
                base = h.build_base(ids[b], store)
                for v in range(5):
                    shared = ancestors[b] & ancestors[v]
                    best = [x for x in shared if not any(x != y and x in ancestors[y] for y in shared)]
                    if len(best) == 1:
                        got = h.certify(base, ids[v], store)
                        self.assertEqual(got.merge_base, ids[best[0]])
                        self.assertEqual(got.ahead, len(ancestors[v] - ancestors[b]))
                    else:
                        with self.assertRaises(h.Unavailable):
                            h.certify(base, ids[v], store)


if __name__ == "__main__":
    unittest.main(verbosity=2)
