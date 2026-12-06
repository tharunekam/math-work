import gzip,tarfile,zipfile,re,shutil,struct,json,hashlib,tempfile
from pathlib import Path
COMPILER='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
NAMESPACE='Erdos142Interval90.AdjacentHalves.'
BASE_ID=15981873252
RUN=47640793698
SOURCE='90c1125afdcd7e8f3b1c4a9347c358ba22483bbf'
PREFIX='research/math-fleet/workers/w382/forest/full22'
LIMIT=4*1024*1024
ALLOWED={'propext','Quot.sound','Classical.choice'}
work=Path(__file__).resolve().parent
MANIFEST=json.loads((work/'full22-original.json').read_bytes())
def digest(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def read_json(path):return json.loads(path.read_bytes())
def package(output, name, files):
    destination = output / name
    with destination.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=3) as zipped:
            with tarfile.open(fileobj=zipped, mode="w") as archive:
                for path in sorted(files):
                    assert path.is_file()
                    entry = archive.gettarinfo(path, arcname=path.name)
                    entry.mtime = 0
                    entry.uid = entry.gid = 0
                    entry.uname = entry.gname = ""
                    entry.mode = 0o644
                    entry.pax_headers = {}
                    with path.open("rb") as stream:
                        archive.addfile(entry, stream)
    return destination

def stage(name,data):
    (work/name).write_bytes(data)
    return dict(path=PREFIX+'/checked/'+name,bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest())
def collect(index, output, objects=None, version=None):
    assert 0 <= index < 24
    label = f"Full22Part{index:02}"
    root = label + "Catalogue"
    name = f"kernel22-part-{index:02}"
    file = Path(__file__).resolve().parent.parent/'original-geom14.zip'
    assert digest(file)=='a59c073e0fe7857a87e30e9929e72d0dcdaa9b1ad6792c961a768318645500df'
    assert file.stat().st_size==218751836
    metadata={'id':15992756798,'digest':'sha256:'+digest(file),'size_in_bytes':file.stat().st_size}
    outer=zipfile.ZipFile(file)
    assert outer.namelist()==[name+'.tar.gz']
    inner=outer.open(name+'.tar.gz')
    with tempfile.TemporaryDirectory(dir=output) as temporary:
        directory = Path(temporary)
        fingerprint = {}
        names = set()
        object_bytes = 0
        with tarfile.open(fileobj=inner, mode="r|gz") as archive:
            for member in archive:
                file = member.name
                assert member.isfile() and Path(file).name == file and file not in names
                assert file.startswith((label, "Audit" + label, name, f"kernel22-words-{index:02}"))
                names.add(file)
                path = directory / file
                if path.suffix == ".olean":
                    object_bytes += member.size
                    handle = archive.extractfile(member)
                    if objects is None:
                        fingerprint[file] = hashlib.file_digest(handle, "sha256").hexdigest()
                    else:
                        destination = objects / file
                        assert not destination.exists()
                        with destination.open("xb") as stream:
                            shutil.copyfileobj(handle, stream)
                        fingerprint[file] = digest(destination)
                else:
                    with path.open("xb") as stream:
                        shutil.copyfileobj(archive.extractfile(member), stream)
                    if path.suffix == ".lean":
                        fingerprint[file] = digest(path)
        inner.close()
        outer.close()
        original = directory / (name + ".json")
        receipt = read_json(original)
        assert receipt["worker"] == SOURCE and COMPILER in receipt["compiler"]
        assert "4.33.1" in receipt["compiler"] and (version is None or version == receipt["compiler"])
        assert receipt["exit_status"] == 0 and receipt["index"] == index and receipt["parts"] == 24
        assert receipt["root"] == root and receipt["files"] == fingerprint
        assert receipt["base_artifact"] == BASE_ID
        cuts = MANIFEST["parts_per_archive"]
        lane, slot = divmod(index, cuts)
        record = MANIFEST["records"][lane]
        first, stop = (record["first"] + (record["stop"] - record["first"]) * p // cuts
                       for p in (slot, slot + 1))
        assert (first, stop) == (receipt["first"], receipt["stop"])
        assert receipt["original_artifact"] == record["artifact"]
        assert receipt["original_trace_sha256"] == record["proof_sha256"]
        count = stop - first
        assert receipt["numeric"]["profiles"] == count
        groups = [label + f"Group{i:04}" for i in range((count + 15) // 16)]
        assert receipt["groups"] == groups
        for module in [*groups, root]:
            for suffix in (".lean", ".olean", ".log", ".command"):
                assert module + suffix in names
            command = read_json(directory / (module + ".command"))
            assert command[1:] == ["-j1", "-o", module + ".olean", module + ".lean"]
            assert not re.search(r"(?m)\b(?:warning|error):", (directory / (module + ".log")).read_text())
        audit = "Audit" + label
        assert read_json(directory / (audit + ".command"))[1:] == ["--json", audit + ".lean"]
        seen = {}
        for line in (directory / (audit + ".jsonl")).read_text().splitlines():
            message = json.loads(line)
            assert message["severity"] == "information"
            match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                                 message["data"].strip())
            assert match and match[1] not in seen
            seen[match[1]] = sorted(s.strip() for s in (match[2] or "").split(",") if s.strip())
        assert seen == receipt["axioms"] and all(set(xs) <= ALLOWED for xs in seen.values())
        assert set(seen) == {NAMESPACE + root + "." + s for s in ("aligned", "family", "upper")}
        words = (directory / f"kernel22-words-{index:02}.bin").read_bytes()
        assert len(words) == 8 * count and hashlib.sha256(words).hexdigest() == receipt["words_sha256"]
        masks = [w for w, in struct.iter_unpack("<Q", words)]
        assert all(w.bit_count() == 22 and w < 2**45 for w in masks) and masks == sorted(set(masks))
        row = {"index": index, "first": first, "stop": stop, "profiles": count, "root": root,
               "groups": len(groups), "run": RUN, "producer": SOURCE, "artifact": metadata["id"],
               "archive_sha256": metadata["digest"], "archive_bytes": metadata["size_in_bytes"],
               "object_bytes": object_bytes, "original_receipt_sha256": digest(original),
               "compiler": receipt["compiler"], "axioms": seen, "numeric": receipt["numeric"],
               "words_sha256": receipt["words_sha256"], "range_kernel_exit_status": 0,
               "catalogue_completeness_kernel_verified": False, "full_upper40_kernel_verified": False}
        if objects is None:
            capsule = package(output, name + "-sources.tar.gz", list(directory.iterdir()))
            row["source_archive_sha256"] = digest(capsule)
            row["source_archive_bytes"] = capsule.stat().st_size
            pieces = []
            with capsule.open("rb") as stream:
                while part := stream.read(LIMIT):
                    pieces.append(stage(capsule.name + f".{len(pieces):03}", part))
            row["source_archive_parts"] = pieces
            row["original_receipt"] = stage(name + ".json", original.read_bytes())
            summary = output / (name + "-recovery.json")
            summary.write_text(json.dumps(row, indent=2) + "\n")
            row["recovery_manifest"] = stage(summary.name, summary.read_bytes())
            print("VERIFIED_ORIGINAL_RANGE " + json.dumps(row, sort_keys=True), flush=True)
        return row, words


row,_=collect(14,work)
(work/'verified-range14.json').write_text(json.dumps(row))
