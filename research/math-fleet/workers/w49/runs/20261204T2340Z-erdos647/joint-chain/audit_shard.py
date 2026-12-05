"""Verify a completed production artifact against its GitHub digest and shard manifest."""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile
import zipfile

from check_summary import check


def audit(archive, github_digest, commit, shard, output, source_dir):
    manifest = json.loads((Path(__file__).parent / "production.json").read_bytes())
    assert 0 <= shard < manifest["shards"]
    first = manifest["first_index"] + shard * manifest["indices_per_shard"]
    count = manifest["indices_per_shard"]
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    assert digest == github_digest.removeprefix("sha256:")
    with zipfile.ZipFile(archive) as raw, tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        work = Path(tmp)
        assert raw.testzip() is None
        assert raw.read("revisions.txt").decode().strip() == f"research={commit} start={first} count={count} shard={shard}"
        inputs = {name: checksum for checksum, name in (line.split() for line in raw.read("inputs.sha256").decode().splitlines())}
        assert set(inputs) == {"search.py", "replay.py", "certificates.py", "production.json"}
        for name, checksum in inputs.items():
            assert hashlib.sha256((source_dir / name).read_bytes()).hexdigest() == checksum
        hashes = {name: checksum for checksum, name in (line.split() for line in raw.read("output.sha256").decode().splitlines())}
        for name in ["evidence.json.gz", "result.json", "replay.json"]:
            payload = raw.read(name)
            assert hashlib.sha256(payload).hexdigest() == hashes[name]
            (work / name).write_bytes(payload)
        check(work)
        result = json.loads((work / "result.json").read_bytes())
        replay = json.loads((work / "replay.json").read_bytes())
        domain = result["domain"]
        assert domain["coefficient"] == manifest["coefficient"] and domain["start_index"] == first
        assert domain["count"] == count and domain["final_index"] == first + count - 1
        assert domain["required_divisors"] == manifest["required_prime_cofactor_shifts"]
        receipt = {
            "source": commit,
            "shard": shard,
            "archive_sha256": digest,
            "input_hashes": inputs,
            "output_hashes": hashes,
            "result": result,
            "replay": replay,
            "search_output": raw.read("search.log").decode(),
            "replay_output": raw.read("replay.log").decode(),
        }
        output.write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--github-digest", required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--source-dir", required=True, type=Path)
    parser.add_argument("--shard", required=True, type=int)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    audit(args.archive, args.github_digest, args.source_commit, args.shard, args.output, args.source_dir)
