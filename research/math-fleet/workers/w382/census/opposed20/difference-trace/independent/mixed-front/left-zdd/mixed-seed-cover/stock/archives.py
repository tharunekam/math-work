"""Verify compiler-object artifacts against their producing run, receipt and per-file hashes."""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile


class Objects:
    def __init__(self, build, work, pack, restore):
        self.build, self.work = build, work
        self.pack, self.restore = pack, restore
        self.catalogues = {}
        self.provenance = []

    @staticmethod
    def api(path, paginate=False):
        cmd = ["gh", "api"]
        if paginate:
            cmd.extend(["--paginate", "--slurp"])
        return subprocess.check_output([*cmd, "repos/tharunekam/math-work/actions/" + path])

    def catalogue(self, run, commit):
        key = (run, commit)
        if key not in self.catalogues:
            meta = json.loads(self.api("runs/" + run))
            assert str(meta["id"]) == run and meta["head_sha"] == commit
            pages = json.loads(self.api(f"runs/{run}/artifacts?per_page=100", paginate=True))
            items = {}
            for page in pages:
                for item in page["artifacts"]:
                    if not item["expired"]:
                        items.setdefault(item["name"], []).append(item)
            self.catalogues[key] = items
        return self.catalogues[key]

    def take(self, artifact, expected, allowed=None, optional=False):
        run, sha = expected["run"], expected["commit"]
        matches = self.catalogue(run,sha).get(artifact, [])
        if not matches:
            if optional:
                return set()
            raise ValueError("Missing dependency " + artifact)
        assert len(matches) == 1, artifact
        item = matches[0]
        if item.get("workflow_run"):
            assert str(item["workflow_run"]["id"]) == run and item["workflow_run"]["head_sha"] == sha
        raw = self.api(f"artifacts/{item['id']}/zip")
        hashed = sha256(raw).hexdigest()
        assert len(raw) == item["size_in_bytes"] and item["digest"] == "sha256:"+hashed
        with ZipFile(BytesIO(raw)) as outer:
            files = outer.namelist()
            assert len(set(files)) == len(files) and outer.testzip() is None
            obj = [n for n in files if Path(n).name=="objects.zip"]
            verification = [n for n in files if Path(n).name=="verified.json"]
            if optional and (not obj or not verification):
                return set()
            assert len(obj)==len(verification)==1, artifact
            receipt = json.loads(outer.read(verification[0]))
            payload = outer.read(obj[0])
        assert all(receipt[k]==v for k,v in expected.items()), artifact
        internal = sha256(payload).hexdigest()
        assert receipt["objects_sha256"] == internal, artifact
        with TemporaryDirectory(dir=self.work) as folder:
            folder=Path(folder)
            exchange=folder/"bundle.zip"
            exchange.write_bytes(payload)
            restored=folder/"checked"
            restored.mkdir()
            manifest=self.restore(exchange,restored,expected)
            ordered=manifest["modules"]
            assert ordered==receipt["modules"] and len(set(ordered))==len(ordered)
            modules=set(ordered)
            keep=modules if allowed is None else modules.intersection(allowed)
            for m in sorted(keep):
                assert (restored/(m+".lean")).is_file() and (restored/(m+".olean")).is_file()
                for file in module_files(restored,m):
                    dest = self.build/file.name
                    if dest.exists():
                        assert dest.read_bytes()==file.read_bytes(), dest
                    else:
                        shutil.copyfile(file,dest)
        self.provenance.append({"name":artifact,"run":run,"commit":sha,"artifact_id":item["id"],
            "artifact_sha256":hashed,"objects_sha256":internal,"checked_modules":len(modules),
            "imported_modules":sorted(keep)})
        return keep

    def export(self, out, modules, metadata):
        if len(set(modules))!=len(modules):
            raise ValueError("Duplicate export modules")
        files=[]
        for module in modules:
            assert (self.build/(module+".olean")).is_file() and (self.build/(module+".lean")).is_file()
            files.extend(module_files(self.build,module))
        return self.pack(out,files,{**metadata,"modules":modules})


def module_files(folder,name):
    return sorted(p for p in folder.glob(name+".*") if p.name in (name+".lean",name+".olean")
                  or p.name.startswith(name+".olean."))
