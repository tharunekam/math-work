"""Offline format tests. Synthetic records exercise parsing, independent of proof validity."""

import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest

import w251_validate_stock as v


class StockFormatTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.proof = self.root / "fixture.lean"
        self.proof.write_bytes(b"-- synthetic format fixture\n")
        self.sha = v.digest(self.proof.read_bytes())
        self.names = dict(file=v.ITEM, type="step", problem=v.STEP, kind="open", polarity="proof",
                          theorem="OMA.solution", imports="OMAReductions." + v.MODULE, errors=[],
                          target="OMA." + v.MODULE + ".H1", prerequisite=f"reductions/{v.PARENT}.lean",
                          needsReduction=v.PARENT, ok=True)
        self.raw = dict(self.names, verdict="accepted",
                        reason="kernel accepted; axioms within propext, Classical.choice, Quot.sound",
                        log="OMA_AUDIT_" + "f"*32 + "\n'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]")
        self.args = SimpleNamespace(mode="worker", results=self.root, proof=self.proof, worker="1"*40,
                                    run_id=42, fork_repo=None, fork_head=None, fork_base=None)
        self.receipt = dict(proof_path=v.ITEM, proof_sha256=self.sha, bytes=self.proof.stat().st_size,
                            checker=v.CHECKER, worker_commit=self.args.worker, formal_conjectures=v.FORMAL,
                            mathlib=v.MATHLIB, lean=v.LEAN, command=["bash","tools/check.sh",v.ITEM,"/fixture/results/verdict.json"],
                            exit_code=0, verdict=self.raw, run="https://github.com/tharunekam/math-work/actions/runs/42",
                            memory_scope="Default hosted runner limit")
        for name, value in {"lint.json": self.names, "verdict.json": self.raw}.items():
            (self.root / name).write_text(json.dumps(value))
        for name, value in {"candidate.sha256": self.sha+"  checker/"+v.ITEM, "lean-version.txt": v.LEAN,
                            "exit-code.txt": "0", "check.log": "", "memory-scope.txt": self.receipt["memory_scope"]}.items():
            (self.root / name).write_text(value+"\n")
        packages = {
            "mathlib": v.MATHLIB,
            "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
            "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
            "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
            "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
            "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
            "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
            "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
            "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
        }
        (self.root / "packages.tsv").write_text("".join(f"{k}\t{v}\n" for k, v in packages.items()))


    def check(self):
        (self.root / "receipt.json").write_text(json.dumps(self.receipt))
        return v.validate(self.args)

    def create_fork(self, alter_tools=False):
        repo = self.root / "git"
        subprocess.run(["git", "init", "-q", "--bare", str(repo)], check=True)
        def git(*args, data=None):
            return subprocess.check_output(["git","-C",str(repo),"-c","user.name=Format Test",
                                            "-c","user.email=test@example.invalid",*args],input=data,text=True).strip()
        def tree(entries):
            rows=[]
            for name, oid in sorted(entries.items()):
                mode = "040000 tree" if isinstance(oid, dict) else "100644 blob"
                if isinstance(oid, dict):
                    oid=tree(oid)
                rows.append(f"{mode} {oid}\t{name}")
            return git("mktree","--missing",data="\n".join(rows)+"\n")
        entries={}
        for path, oid in v.INPUT_BLOBS.items():
            directory, leaf=path.split("/")
            entries.setdefault(directory,{})[leaf]=oid
        if alter_tools:
            entries["tools"]["lint.py"]="f"*40
        base=git("commit-tree",tree(entries),"-m","fixture base")
        entries["proofs"]={v.ITEM.split("/")[1]:git("hash-object","-w","--stdin",data=self.proof.read_text())}
        head=git("commit-tree",tree(entries),"-p",base,"-m","fixture head")
        self.args.mode="clean-fork"
        self.args.fork_repo, self.args.fork_head, self.args.fork_base = repo, head, base
        self.receipt["workflow_commit"]=self.receipt.pop("worker_commit")
        self.receipt.update(submission_commit=head,checker=base)
        (self.root/"fork-diff.tsv").write_text(f"A\t{v.ITEM}\n")

    def test_worker_and_mixed_schema(self):
        self.assertEqual(self.check()["checker"],v.CHECKER)
        self.receipt["submission_commit"]="2"*40
        with self.assertRaisesRegex(ValueError,"worker stock format"):
            self.check()

    def test_clean_fork_and_wrong_bindings(self):
        self.create_fork()
        self.assertEqual(self.check()["checker"], self.args.fork_base)
        for field in ("checker","workflow_commit","submission_commit"):
            old=self.receipt[field]
            self.receipt[field]="a"*40
            with self.subTest(field=field), self.assertRaisesRegex(ValueError,"mismatch"):
                self.check()
            self.receipt[field]=old
        (self.root/"fork-diff.tsv").write_text(f"A\t{v.ITEM}\nA\tother\n")
        with self.assertRaisesRegex(ValueError,"fork-diff.tsv"):
            self.check()

    def test_identifies_changed_input(self):
        self.create_fork(alter_tools=True)
        with self.assertRaisesRegex(ValueError,"tools/lint.py: expected [0-9a-f]{40}, found f{40}"):
            self.check()


if __name__ == "__main__":
    unittest.main()
