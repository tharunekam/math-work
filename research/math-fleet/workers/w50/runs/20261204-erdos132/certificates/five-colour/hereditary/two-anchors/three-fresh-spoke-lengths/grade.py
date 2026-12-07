"""Compile the declared dependency order with exact source and axiom inventories."""
import hashlib, json, os, re, shutil, subprocess, sys
from pathlib import Path

here = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
groups = {"orders":["FourMissingGrid","FourMissingOrders"],"dodecagon":["DodecagonSpokeSharpness"],"bridge":["FourSpokeCertificateCore","FourSpokeChart","IntegerPolynomialTape","FourSpokeTapeChart","ObserverPaletteReindex","FourSpokeLocalEvidence"]}
pins = {"FourSpokeCertificateCore":"f32d679351db5b8ae787ef828475fade7ffdb5f1376346aa8661311d3059c62f","FourSpokeChart":"4c34e158494d6051c0bf329b71b6b06d00d717a6964c95284fdf1819e8581303","IntegerPolynomialTape":"c7b0908bb019b4d3a8e72840f71fc3025f90addb89db0d167c73ab18fe080cee","FourSpokeTapeChart":"dedaa48ef864753f5d8051ab7660189b60cf429e11108177e0556b173da6406b","FourMissingGrid":"828ad18f1bdc9eaf7a7011eb1fc01b3a430e298dc7bbad99cc1ab3131277b852","FourMissingOrders":"52525d47346e06e52346fbd3f50de1ee7de70cc7da005ba6c68a66ad971cbfb6","DodecagonSpokeSharpness":"5e21d25903fc2e94264b08516c1eb2f89e16fce95410544827f236326907ac56","ObserverPaletteReindex":"4dcb01e91f2b4d209bbe10572c4a9abe1d94300d813c68b7ef24edf3839b371a","FourSpokeLocalEvidence":"fa23efa8883f08827a09ad2117932cec7651085016a6cc33345c1363ef152639"}
siblings = set(["FourSpokeCertificateCore","FourSpokeChart","IntegerPolynomialTape","FourSpokeTapeChart"])
allow = {"Classical.choice", "Quot.sound", "propext"}
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "4.33.1" not in version or "819816b2e0a3" not in version:
    raise ValueError(version)
receipt = {"head": os.environ["GITHUB_SHA"], "version": version, "modules": []}
env = dict(os.environ)
env["LEAN_PATH"] = str(out) + os.pathsep + env.get("LEAN_PATH", "")
for module in groups[sys.argv[2]]:
    folder = here.parent / "seven-first-cross-stock" if module in siblings else here
    source = folder / (module + ".lean")
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    if digest != pins[module]:
        raise ValueError((module, digest))
    shutil.copyfile(source, out / source.name)
    command = ["lean", "-j1", "-o", module + ".olean", source.name]
    process = subprocess.run(command, cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = process.stdout.decode("utf-8")
    print(log, flush=True)
    reports = dict(re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log))
    expected = set(re.findall(r"^#print axioms ([\w.]+)", source.read_text(encoding="utf-8"), re.M))
    forbidden = {a.strip() for names in reports.values() for a in names.split(",") if a.strip()} - allow
    good = process.returncode == 0 and expected <= reports.keys() and not forbidden and "uses 'sorry'" not in log
    record = {"module": module, "source_sha256": digest, "command": command, "exit": process.returncode,
              "stdout": log, "expected": sorted(expected), "reports": reports, "passed": good}
    if good:
        record["olean_sha256"] = hashlib.sha256((out / (module + ".olean")).read_bytes()).hexdigest()
    receipt["modules"].append(record)
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    if not good:
        raise SystemExit(1)
