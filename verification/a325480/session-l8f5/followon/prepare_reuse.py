"""Copy only authenticated unchanged ancestor/support objects from the successful seed-25 run."""
import argparse
import json
from pathlib import Path
import shutil
import sys

# Python -I intentionally omits script-directory imports. Add only this pinned
# helper directory, never the caller's working directory or ambient PYTHONPATH.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from evidence import authenticate, copy_modules, download, need, runtime, seed_manifest, sha, write_json


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("reuse", type=Path)
    cli.add_argument("request", type=Path)
    for name in ("worker", "seeds", "formal", "origin-work", "output"):
        cli.add_argument("--" + name, type=Path, required=True)
    args = cli.parse_args()
    pins = json.loads(args.reuse.read_bytes())
    request = json.loads(args.request.read_bytes())
    need(pins["schema"] == "a325480-seed25-artifact-reuse-v1", "Wrong reuse schema")
    need(pins["seed"] == 25, "The reusable environment must come from the complete seed-25 run")
    rt, search, _, _ = runtime(args.formal, request)
    extraction = download(pins["origin"], args.origin_work.resolve())
    provenance = args.output / "provenance/seed-25"
    provenance.mkdir(parents=True, exist_ok=True)
    for name in ("download.json", "source-workflow.yml"):
        shutil.copyfile(args.origin_work / name, provenance / name)
    manifest = seed_manifest(25, request, args.worker.resolve(), args.seeds.resolve())
    result, authenticated = authenticate(extraction, pins["origin"], request, 25, manifest, rt, search)
    common = [row["module"] for row in request["dependencies"]]
    copy_modules(result, args.output.resolve(), common)
    authenticated.update(copied_modules=common, original_commands_and_logs_preserved=True,
                         reuse_pin_sha256=sha(args.reuse), followon_request_sha256=sha(args.request))
    write_json(args.output / "reuse-certificate.json", authenticated)
    print("Authenticated and copied", len(common), "unchanged canonical/support modules; no Lean execution claimed by this step.")


if __name__ == "__main__":
    main()
