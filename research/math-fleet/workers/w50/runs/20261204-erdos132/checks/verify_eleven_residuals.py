"""Check the 11-site reduction using the original four shards and the physical classification."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from restore_field_shards import REPO, api, digest, restore_run, unpack_checked

COMPACT_RUN = 47775313861
COMPACT_WORKFLOW_COMMIT = "718277a5c27798d8ad8ef099c42c337f1513ce70"
COMPACT_COMMIT = "dc65c2b4647c2d9499a95f19e8661699111293bc"
PRIMARY_COMMIT = "6e8fa2541f4853486857130c5bc82f5bd4694909"

def obtain(run, source, name, output):
    all_artifacts = api(f"actions/runs/{run}/artifacts?per_page=100")["artifacts"]
    matches = [a for a in all_artifacts if a["name"] == name and not a["expired"]
               and a["workflow_run"]["id"] == run and a["workflow_run"]["head_sha"] == source]
    if len(matches) != 1:
        raise ValueError(f"missing unique archive for {name} at {source}")
    meta, = matches
    with output.open("wb") as stream:
        subprocess.run(["gh","api",f"repos/{REPO}/actions/artifacts/{meta['id']}/zip"],check=True,stdout=stream)
    if digest(output) != meta["digest"].removeprefix("sha256:") or output.stat().st_size != meta["size_in_bytes"]:
        raise ValueError("artifact bytes differ from GitHub's digest")
    return {"id":meta["id"],"digest":meta["digest"],"source":source,"run":run}

def copy_packed(zipped, name, destination):
    with zipped.open(name) as original, destination.open("wb") as out:
        shutil.copyfileobj(original, out)

def check_original_inputs(directories):
    found = {}
    for folder in directories:
        for source in folder.rglob("*.lean"):
            relative = source.relative_to(folder).as_posix()
            checksum = digest(source)
            if relative in found and found[relative] != checksum:
                raise ValueError(f"incompatible checked sources for {relative}: {found[relative]} and {checksum}")
            found[relative] = checksum
    return found

def load_compact(packet, pinned, provider, work, receipt):
    from assemble_nine_ten import NAMES, RETAINED_SLOT, slot
    remote = api(f"actions/runs/{COMPACT_RUN}")
    if remote["head_sha"] != COMPACT_WORKFLOW_COMMIT or remote["path"] != ".github/workflows/w50-compact-four-colour-physical.yml":
        raise ValueError("incorrect compact classifier producer")
    classifier = provider/"certificates/five-colour/four-colour-amalgamation"
    compact = work/"compact"
    compact.mkdir()
    if remote["conclusion"] == "success":
        zipped_file = work/"compact.zip"
        provenance = obtain(COMPACT_RUN, COMPACT_WORKFLOW_COMMIT, "checked-compact-four-colour-physical", zipped_file)
        with TemporaryDirectory(dir=work) as temporary, ZipFile(zipped_file) as archive:
            temp = Path(temporary)
            manifest = json.loads(archive.read("compact-classification.json"))
            grade = json.loads(archive.read("amalgamation-geometry-grade.json"))
            (receipt/"compact-grade.json").write_text(json.dumps(grade,indent=2)+"\n")
            payload = manifest["objects_and_source"]
            if payload.get("AmalgamationBatch.lean") != digest(classifier/"AmalgamationBatch.lean"):
                raise ValueError("compact proof archive does not contain the corrected recovery theorem")
            if grade["mode"] != "all" or grade["finite_branches"] != 23712 or manifest["finite_branches"] != 23712:
                raise ValueError("incomplete compact coverage")
            expected_providers = {slot(m["name"]):m for m in json.loads(
                (packet/"certificates/nine-ten-checked-release.json").read_text())["artifacts"]
                if slot(m["name"]) != RETAINED_SLOT}
            if (set(expected_providers) != set(NAMES)-{RETAINED_SLOT} or
                {slot(m["name"]):m for m in manifest["providers"]} != expected_providers or
                manifest["primary_release_sha256"] != digest(pinned/"certificates/nine-ten-checked-release.json")):
                raise ValueError("incompatible original classification providers")
            modules = {m["name"]:m for m in grade["modules"]}
            if not {f"AmalgamationLevel{n}" for n in range(6,11)} <= modules.keys():
                raise ValueError("classification induction missing")
            for name, row in modules.items():
                if row["exit_code"] != 0 or payload[name+".lean"] != row["source"] or payload[name+".olean"] != row["object"]:
                    raise ValueError("an imported classification module failed its original grade: "+name)
            packed = temp/"compact.tar.zst"
            copy_packed(archive, "compact-classification.tar.zst", packed)
            unpack_checked(packed, payload, temp, compact)
        zipped_file.unlink()
    else:
        # The identical pinned classifier can be checked from its original sources while its sibling run is pending.
        verify = work/"compact-native"
        output = receipt/"compact-native"
        subprocess.run([sys.executable,str(classifier/"grade_geometry.py"),str(pinned),str(verify),str(output),"all"],check=True)
        subprocess.run([sys.executable,str(classifier/"archive_compact.py"),str(verify/"amalgamation"),str(output)],check=True)
        compact = verify/"amalgamation"
        provenance = {"source":COMPACT_COMMIT,"primary_source":PRIMARY_COMMIT,"method":"original stock Lean build"}
    provenance["classifier_source"] = COMPACT_COMMIT
    (receipt/"compact-provenance.json").write_text(json.dumps(provenance,indent=2)+"\n")
    return compact

def physical_leaf_sources(packet, work, receipt):
    """Keep every public blocked declaration and build its physical proof from the stock bank."""
    from generate_exceptional_stock_blocks import emit
    import importlib.util
    script = packet / "checks/adapt-eleven-stock-blocks.py"
    spec = importlib.util.spec_from_file_location("physical_block_adapter", script)
    adapter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    generated = work / "physical-leaves"
    modules = emit(packet, generated)
    original = packet / "certificates/eleven-core/exceptional-lean"
    adapted = 0
    for path in sorted(original.glob("*.lean")):
        target = generated / path.name
        if path.stem.startswith("ExceptionalBlocks"):
            adapted += adapter.adapt_existing(path, target)
        elif target.exists():
            raise ValueError("duplicate generated Lean source " + path.name)
        else:
            target.symlink_to(path)
    if adapted != 433 or len(modules) != 13:
        raise ValueError("wrong number of exceptional leaf replacements")
    archive = receipt / "physical-leaf-sources"
    archive.mkdir()
    for path in sorted(generated.glob("*.lean")):
        if not path.is_symlink():
            shutil.copyfile(path, archive / path.name)
    hashes = {path.name: digest(path) for path in sorted(archive.glob("*.lean"))}
    if len(hashes) != 26:
        raise ValueError("missing generated wrappers or original-signature adapters")
    (receipt / "physical-leaf-sources.json").write_text(json.dumps({
        "uses_of_checked_96":431, "uses_of_two_circles":2, "uses_of_main_roots":15,
        "all_leaf_theorems":448, "sources":hashes}, indent=2) + "\n")
    return generated, set(modules)

def main():
    packet,pinned,provider,work,receipt = (Path(x).resolve() for x in sys.argv[1:])
    sys.path.insert(0, str(packet/"certificates"))
    from assemble_nine_ten import main as assemble
    work.mkdir()
    receipt.mkdir(exist_ok=True)
    fields = work/"field-imports"
    fields.mkdir()
    head = os.environ["GITHUB_SHA"]
    run = int(os.environ["GITHUB_RUN_ID"])
    restore_run(run, head, fields, receipt)
    with TemporaryDirectory(dir=work) as temporary:
        temp = Path(temporary)
        zipped = temp/"atlas.zip"
        meta = obtain(run, head, "w50-eleven-root-atlas", zipped)
        with ZipFile(zipped) as archive:
            rows = archive.read("atlas-sha256sums.txt").decode().splitlines()
            hashes = dict((name,checksum) for checksum,name in (line.split() for line in rows))
            native = json.loads(archive.read("FieldRootAtlas.json"))
            if (native["research_commit"] != head or not native["clean"] or native["exit_status"] != 0
                or not native["axiom_reports"] or native["source_sha256"] != hashes["FieldRootAtlas.lean"]):
                raise ValueError("final 165-word audit missing")
            if len([f for f in hashes if f.endswith(".lean")]) != 24:
                raise ValueError("incomplete atlas modules")
            packed = temp/"atlas.tar.zst"
            copy_packed(archive, "atlas-compiled.tar.zst", packed)
            unpack_checked(packed, hashes, temp, fields)
        (receipt/"atlas-provenance.json").write_text(json.dumps(meta,indent=2)+"\n")
    imports = assemble(packet/"certificates/nine-ten-checked-release.json", work/"nine-ten", packet,
                       eleven_deletion=True, targets=["ElevenPhysicalInputs"])
    compact = load_compact(packet, pinned, provider, work, receipt)
    # The local nine-ten root also contains every provider subdirectory. Only its own top-level Lean files are imports.
    distinct = check_original_inputs([fields,compact,*imports[1:]])
    for s in imports[0].glob("*.lean"):
        if s.name in distinct and distinct[s.name] != digest(s):
            raise ValueError("inconsistent eleven-site reduction source: "+s.name)
    local = work/"endpoint"
    local.mkdir()
    targets = ["ElevenCatalogueClosure","ElevenClassifiedWords","ElevenThirteenResiduals"]
    for name in targets:
        shutil.copyfile(packet/"certificates/integration"/(name+".lean"), local/(name+".lean"))
    env = os.environ.copy()
    canonical = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(local),str(fields),str(compact),*map(str,imports),*canonical])
    # grade-eleven-fields writes to ../receipt relative to its working directory.
    grade_receipt = work/"receipt"
    if grade_receipt != receipt:
        grade_receipt.symlink_to(receipt,target_is_directory=True)
    subprocess.run([sys.executable,str(packet/"checks/grade-eleven-fields.py"),*targets],cwd=local,env=env,check=True)
    from order_proof_modules import DIRECTORIES, order
    compiled = {path.stem for folder in [fields,compact,*imports,local] for path in folder.glob("*.olean")}
    leaf_sources, physical_modules = physical_leaf_sources(packet, work, receipt)
    paths = order(packet, ["ElevenSharpMinimum"], compiled,
                  (*DIRECTORIES, leaf_sources, "certificates/eleven-core/stock-physical"))
    names = {p.stem for p in paths}
    if not physical_modules <= names or not {"ExceptionalTwoPins","ExceptionalCatalogueTransfer"} <= names:
        raise ValueError("the final theorem did not consume the full physical leaf transfer")
    for source in paths:
        shutil.copyfile(source, local/source.name)
    subprocess.run([sys.executable,str(packet/"checks/grade-eleven-fields.py"),*[p.stem for p in paths]],
                   cwd=local,env=env,check=True)
    for name in [*targets,"ElevenSixResiduals","ElevenTwoRare","ElevenSharpMinimum"]:
        shutil.copyfile(local/(name+".lean"), receipt/(name+".lean"))
        shutil.copyfile(local/(name+".olean"), receipt/(name+".olean"))
    final = json.loads((receipt/"ElevenTwoRare.json").read_text())
    if not final["clean"] or final["exit_status"] or final["axiom_reports"] != 1:
        raise ValueError("missing complete axiom report for the eleven-point theorem")
    sharp = json.loads((receipt/"ElevenSharpMinimum.json").read_text())
    if not sharp["clean"] or sharp["exit_status"] or sharp["axiom_reports"] != 1:
        raise ValueError("missing precise minimum grade")
    print("Verified the universal eleven-site lower bound and the official equality minRareCount 11 = 2.", flush=True)

if __name__ == "__main__":
    main()
