"""Publish a proof capsule to W117-chunks using a non-forced Git ref update."""
import base64
import hashlib
import json
import os
import time
import urllib.error
import urllib.request

branch = "research/math-fleet/w117-chunks"
repo = os.environ["GITHUB_REPOSITORY"]
api = "https://api.github.com/repos/" + repo
auth = {"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept":"application/vnd.github+json"}
def request(route, data=None, method=None):
    raw = None if data is None else json.dumps(data).encode()
    req = urllib.request.Request(api+route, data=raw, method=method, headers=auth)
    for retry in range(4):
        try:
            with urllib.request.urlopen(req, timeout=90) as response:
                return json.load(response)
        except urllib.error.HTTPError as error:
            if error.code < 500 or retry == 3: raise
            time.sleep(2**retry)
def blob(raw):
    result = request("/git/blobs", {"encoding":"base64","content":base64.b64encode(raw).decode()})["sha"]
    assert result == hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    return result
def publish(git_prefix, name, files, title):
    entries = [dict(path=git_prefix+"/"+name+"/"+path, mode="100644",type="blob",sha=blob(raw)) for path,raw in files.items()]
    for retry in range(12):
        head = request("/git/ref/heads/"+branch)["object"]["sha"]
        parent = request("/git/commits/"+head)["tree"]["sha"]
        tree = request("/git/trees",{"base_tree":parent,"tree":entries})["sha"]
        if tree == parent: return head
        commit = request("/git/commits",{"message":title,"tree":tree,"parents":[head]})["sha"]
        try:
            new = request("/git/refs/heads/"+branch,{"sha":commit,"force":False},"PATCH")
            assert new["object"]["sha"] == commit
            return commit
        except urllib.error.HTTPError as err:
            if err.code not in (409,422) or retry==11: raise
            time.sleep(min(1+retry,11))
