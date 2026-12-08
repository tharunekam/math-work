"""Inspect the 575 retained lines of the published Brent file and the three native FactorDB replies."""
import hashlib
import io
import json
import os
import pathlib
import re
import urllib.request
import zipfile


class CrossHost(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        out = super().redirect_request(request, fp, code, msg, headers, newurl)
        if out is not None:
            out.remove_header("Authorization")
        return out


def main():
    req = urllib.request.Request(
        "https://api.github.com/repos/tharunekam/math-work/actions/artifacts/16128439268/zip",
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"], "User-Agent": "E1052-arithmetic"})
    with urllib.request.build_opener(CrossHost()).open(req, timeout=30) as response:
        data = response.read()
    digest = hashlib.sha256(data).hexdigest()
    assert digest == "87eb270bc0e1772a0cdaa13614122802f3cebfb54938ebb38c12a0b5e12d7ffe"
    targets = {"source": 2**3328+1, "C": (2**3328+1)//((2**256+1)*13313*39937),
               "A": (13313**64+1)//2, "B": (39937**64+1)//2}
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        all_files = {pathlib.PurePosixPath(p).name: z.read(p) for p in z.namelist() if not p.endswith("/")}
    raw = all_files["archive-3328-matches.txt"]
    lines = raw.splitlines()
    assert len(lines) == 575
    parsed = []
    for line in lines:
        fields = re.findall(rb"\d+", line)
        if len(fields) >= 3:
            b, e, factor = map(int, fields[:3])
            parsed.append((b,e,"+" if b"+" in line else "-",factor))
    assert parsed
    candidates = sorted({factor for _,_,_,factor in parsed})
    hits = {k: [str(f) for f in candidates if 1<f<n and n%f==0] for k,n in targets.items()}
    echoed = {}
    for k in ("A","B","C"):
        doc = json.loads(all_files[k+".json"])
        assert doc["status"]=="C"
        assert [(int(f),int(e)) for f,e in doc["factors"]] == [(targets[k],1)]
        echoed[k] = doc["id"]
    known = [line.decode("ascii") for line in lines if re.match(rb"^\s*2\s+3328(?:\s|[+-])", line)]
    record = {"originalRun":47968789781, "originalArtifact":16128439268, "archiveSHA256":digest,
              "lines":len(lines), "parsed":len(parsed), "distinctFactorFields":len(candidates),
              "exactSourceRows":known, "properDivisors":hits, "factorDBRecordIDs":echoed}
    out = pathlib.Path("results")
    out.mkdir(exist_ok=True)
    (out/"original-brent-and-factordb.json").write_text(json.dumps(record,indent=2)+"\n")
    print("OMA_BRENT_RESULT",json.dumps(record),flush=True)


if __name__=="__main__":
    main()
