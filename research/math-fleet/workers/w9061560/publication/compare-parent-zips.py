import hashlib, io, json, pathlib, re, subprocess, sys, zipfile

requests = json.loads(pathlib.Path(sys.argv[1]).read_text())
for role, r in requests.items():
    api = lambda tail: subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/" + tail])
    job = json.loads(api("actions/jobs/" + str(r["job"])))
    assert (job["run_id"], job["id"], job["run_attempt"], job["conclusion"]) == (r["run"], r["job"], r["attempt"], "success")
    art = json.loads(api("actions/artifacts/" + str(r["artifact"])))
    assert art["workflow_run"]["id"] == r["run"] and art["name"] == r["name"]
    assert art["digest"] == "sha256:" + r["zip_sha256"] and art["size_in_bytes"] == r["zip_size"]
    raw = api("actions/artifacts/" + str(r["artifact"]) + "/zip")
    assert len(raw) == r["zip_size"] and hashlib.sha256(raw).hexdigest() == r["zip_sha256"]
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        names = [i.filename for i in archive.infolist() if not i.is_dir()]
        assert len(names) == len(set(names))
        files = {name: archive.read(name) for name in names}
    seen = set()
    for line in files["SHA256SUMS"].decode().splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  (?:\./)?(.+)", line)
        assert m
        h, name = m.groups()
        assert name not in seen and name in files and hashlib.sha256(files[name]).hexdigest() == h
        seen.add(name)
    assert seen == set(files) - {"SHA256SUMS"}
    verdict = files["verdict.json"]
    assert verdict == pathlib.Path(r["archived_verdict"]).read_bytes()
    assert hashlib.sha256(verdict).hexdigest() == r["verdict_sha256"]
    assert hashlib.sha1(b"blob " + str(len(verdict)).encode() + b"\0" + verdict).hexdigest() == r["verdict_git_blob"]
    parsed = json.loads(verdict)
    assert parsed["file"] == r["file"] and parsed["verdict"] == "accepted" and parsed["ok"] and not parsed["errors"]
    assert files["checker.exit"].strip() == b"0"
    source = json.loads(files["input.json"])
    assert source["git_blob"] == r["source_blob"]
    print("ORIGINAL_VERDICT_CONFIRMED", role, json.dumps({"job":r["job"],"artifact":r["artifact"],"sha256":r["zip_sha256"],"members":sorted(files),"verdict_sha256":r["verdict_sha256"],"file":r["file"]}, sort_keys=True))
