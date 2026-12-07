"""Recover the raw per-file verdicts from the original warm stock run."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import urllib.request
from zipfile import ZipFile

files = {
    "whole-interval": (16039099306,3331,"f708ab7075bc57197f5feb2f8264359df779036bd447d807078b651f289fbf59"),
    "dense-half": (16040595750,3329,"a1d5cc9e9a22e0724e3650312fbd1452c79ead5c9afa2f66533e2d61bb902a10"),
    "half-capacity": (16040604221,3469,"59be947a794afe63f96b04aa8754ed7373d3ec9bb854263a1e043c6a2a620cae"),
    "extremal-continuation": (16041691979,3121,"4ba2b35ac2a85ae688f32824d649342a7c64ad411900cac435f0d35ad877c0d1"),
}
class Redirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, *args):
        new=super().redirect_request(request,*args)
        if new is not None: new.remove_header("Authorization")
        return new

client=urllib.request.build_opener(Redirect())
for member,(identifier,size,digest) in files.items():
    req=urllib.request.Request(f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{identifier}/zip",
        headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"X-GitHub-Api-Version":"2022-11-28"})
    with client.open(req,timeout=120) as response: raw=response.read()
    assert len(raw)==size and hashlib.sha256(raw).hexdigest()==digest
    with ZipFile(io.BytesIO(raw)) as z:
        assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
        for name in ["verdict.json","command.txt","checker.exit","checker.stderr","checker.stdout","platform.json","canonical.txt","producer.txt","lint.json"]:
            data=z.read(name)
            path=Path("original")/member/name
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(data)
            print("W382_ORIGINAL_FILE "+json.dumps({"member":member,"id":identifier,"name":name,
                  "size":len(data),"sha256":hashlib.sha256(data).hexdigest(),
                  "base64":base64.b64encode(data).decode("ascii")}),flush=True)
