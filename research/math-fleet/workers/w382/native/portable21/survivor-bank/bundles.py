"""Exchange ordinary Lean sources and objects between disjoint proof jobs in one run."""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import subprocess
from zipfile import ZipFile

class Bundles:
    def __init__(self,build,output,run,sha,compiler,pack,restore):
        self.build=build
        self.output=output
        self.run=run
        self.pack=pack
        self.restore=restore
        self.expected={"run":run,"commit":sha,"compiler":compiler,"exit_status":0}
        self.imports=[]
    def save(self,kind,modules):
        files=[]
        for m in modules:
            paths=[p for p in self.build.glob(m+".*") if
                   p.name==m+".lean" or p.name==m+".olean" or p.name.startswith(m+".olean.")]
            assert self.build/(m+".lean") in paths and self.build/(m+".olean") in paths
            files.extend(paths)
        meta={**self.expected,"kind":kind,"modules":modules}
        return self.pack(self.output/"objects.zip",files,meta)
    def fetch(self,kind):
        def api(path):
            return subprocess.check_output(["gh","api","repos/tharunekam/math-work/actions/"+path])
        name="survivor-bank-"+kind+"-"+self.run
        found=json.loads(api("runs/"+self.run+"/artifacts?per_page=100"))["artifacts"]
        matches=[a for a in found if a["name"]==name and not a["expired"]]
        assert len(matches)==1,name
        meta=json.loads(api("artifacts/"+str(matches[0]["id"])))
        assert str(meta["workflow_run"]["id"])==self.run and meta["workflow_run"]["head_sha"]==self.expected["commit"]
        raw=api("artifacts/"+str(meta["id"])+"/zip")
        assert sha256(raw).hexdigest()==meta["digest"].removeprefix("sha256:") and len(raw)==meta["size_in_bytes"]
        with ZipFile(BytesIO(raw)) as z:
            assert z.testzip() is None
            obj=[n for n in z.namelist() if Path(n).name=="objects.zip"]
            assert len(obj)==1
            packed=z.read(obj[0])
        temp=self.output.parent/("input-"+kind+".zip")
        temp.write_bytes(packed)
        result=self.restore(temp,self.build,{**self.expected,"kind":kind})
        temp.unlink()
        self.imports.append({"kind":kind,"artifact":meta["id"],"verified_archive_sha256":sha256(raw).hexdigest(),
                             "verified_object_bundle_sha256":sha256(packed).hexdigest()})
        return result["modules"]
