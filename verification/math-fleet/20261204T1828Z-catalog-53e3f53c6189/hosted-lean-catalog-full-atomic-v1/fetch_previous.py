#!/usr/bin/env python3
"""Fetch the exact previously accepted probe ZIP without forwarding credentials."""
import argparse, hashlib, json, os, stat, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path, PurePosixPath
REF_SHA = "08b5eba38955711125964ebd2413f95f37fea79b34a76c5c076ccd5d1b2bb7b1"
API = "https://api.github.com/repos/tharunekam/math-work/actions/artifacts/15878942896"
NAME = "c3333-catalog-rup-probes-11d05b8c7337e60e56504abecbd3c007f1759811-1"
COMMIT = "11d05b8c7337e60e56504abecbd3c007f1759811"
def need(ok,msg):
    if not ok: raise ValueError(msg)
def sha(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as stream:
        for b in iter(lambda:stream.read(1048576),b""):h.update(b)
    return h.hexdigest()
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):return None
def main():
    p=argparse.ArgumentParser()
    p.add_argument("--reference",type=Path,required=True)
    p.add_argument("--destination",type=Path,required=True)
    p.add_argument("--receipt",type=Path,required=True)
    a=p.parse_args()
    need(sha(a.reference)==REF_SHA,"Prior integrity reference changed")
    ref=json.loads(a.reference.read_text())
    token=os.environ.get("FLEET_ARTIFACT_TOKEN")
    need(bool(token),"Read-only artifact token unavailable")
    opener=urllib.request.build_opener(NoRedirect())
    def request(url):
        return urllib.request.Request(url,headers={"Authorization":"Bearer "+token,
            "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
            "User-Agent":"math-fleet-pinned-artifact-reuse"})
    with opener.open(request(API),timeout=30) as response:
        meta=json.loads(response.read(1048576))
    need(meta["id"]==15878942896 and meta["name"]==NAME and meta["expired"] is False,
         "Artifact identity or availability changed")
    need(meta["workflow_run"]["id"]==47405204675 and meta["workflow_run"]["head_sha"]==COMMIT,
         "Artifact source run changed")
    need(meta["size_in_bytes"]==ref["zip_bytes"] and
         meta["digest"]=="sha256:"+ref["zip_sha256"],"Artifact byte metadata changed")
    location=None
    try:
        with opener.open(request(API+"/zip"),timeout=30):
            raise ValueError("Expected temporary download redirect")
    except urllib.error.HTTPError as error:
        need(error.code in (301,302,303,307,308),"Artifact download redirect failed")
        location=error.headers.get("Location")
        error.close()
    need(location and urllib.parse.urlparse(location).scheme=="https","Expected HTTPS download")
    # The new request below has no authorization header.
    token=None
    a.destination.mkdir(parents=True,exist_ok=False)
    archive=a.destination.parent/(a.destination.name+".zip")
    need(not archive.exists(),"Refusing an existing archive")
    length=0;h=hashlib.sha256()
    with urllib.request.urlopen(location,timeout=90) as src,archive.open("xb") as out:
        while True:
            block=src.read(1048576)
            if not block:break
            length+=len(block)
            need(length<=ref["zip_bytes"],"Archive exceeds pinned length")
            h.update(block);out.write(block)
    need(length==ref["zip_bytes"] and h.hexdigest()==ref["zip_sha256"],"Archive identity mismatch")
    expected={item["path"]:item for item in ref["files"]}
    with zipfile.ZipFile(archive) as z:
        members=[m for m in z.infolist() if not m.is_dir()]
        need(len({m.filename for m in members})==len(members),"Duplicate ZIP member")
        need({m.filename for m in members}==set(expected),"ZIP member inventory changed")
        for member in members:
            path=PurePosixPath(member.filename);identity=expected[member.filename]
            need(not path.is_absolute() and ".." not in path.parts and "\\" not in member.filename,
                 "Unsafe ZIP path")
            need(not stat.S_ISLNK(member.external_attr>>16),"ZIP symlink prohibited")
            need(member.file_size==identity["bytes"],"ZIP member length changed")
            dst=a.destination.joinpath(*path.parts);dst.parent.mkdir(parents=True,exist_ok=True)
            digest=hashlib.sha256()
            with z.open(member) as src,dst.open("xb") as out:
                for block in iter(lambda:src.read(1048576),b""):
                    digest.update(block);out.write(block)
            need(digest.hexdigest()==identity["sha256"],"ZIP member hash changed: "+member.filename)
    archive.unlink()
    receipt={"kind":"exact_passed_probe_artifact_download","status":"reused_verified",
        "artifact_id":15878942896,"run_id":47405204675,"evidence_commit":COMMIT,
        "zip_bytes":length,"zip_sha256":h.hexdigest(),"reference_sha256":REF_SHA,
        "verified_file_count":len(expected),"all_member_bytes_verified":True,
        "temporary_storage_credentials_forwarded":False,"fresh_kernel_compilation_performed":False,
        "official_checked":False}
    a.receipt.parent.mkdir(parents=True,exist_ok=True)
    a.receipt.write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,indent=2))
if __name__=="__main__":main()
