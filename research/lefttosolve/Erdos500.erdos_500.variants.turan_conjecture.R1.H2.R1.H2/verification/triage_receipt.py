"""Read a pinned helper receipt, including a downloaded Actions artifact, and group failures."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import zipfile

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DIAGNOSTIC = re.compile(r"^(?:(?P<file>.*?\.lean):(?P<line>\d+):(?P<column>\d+):\s*)?(?P<severity>error|warning|information):\s*(?P<message>.*)")
AXIOMS = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$")
AXIOM_FREE = re.compile(r"^'([^']+)' does not depend on any axioms$")


def read_receipt(path, member):
    if path.is_dir():
        candidates = sorted(path.rglob(member or "helper-receipt.json"))
        if len(candidates) != 1:
            raise ValueError(f"Expected one helper receipt under {path}, found {len(candidates)}")
        return read_receipt(candidates[0], None)
    if zipfile.is_zipfile(path):
        with zipfile.ZipFile(path) as archive:
            choices = [name for name in archive.namelist()
                       if name == member or member is None and Path(name).name == "helper-receipt.json"]
            if len(choices) != 1:
                raise ValueError(f"Select one archive member with --member, candidates {choices}")
            return json.loads(archive.read(choices[0])), f"{path}!{choices[0]}"
    return json.loads(path.read_bytes()), str(path)


def diagnostics(output):
    entries = []
    for line in output.splitlines():
        match = DIAGNOSTIC.match(line)
        if match:
            item = match.groupdict()
            for key in ["line", "column"]:
                item[key] = int(item[key]) if item[key] else None
            entries.append(item)
        elif entries:
            entries[-1]["message"] += "\n" + line
        elif line.strip():
            entries.append({"severity": "output", "file": None, "line": None, "column": None,
                            "message": line})
    return entries


def audit_details(audit, expected):
    actual = []
    faults = []
    output = re.sub(r"\n[ \t]+", " ", audit.get("output", ""))
    for line in output.splitlines():
        free = AXIOM_FREE.fullmatch(line)
        props = AXIOMS.fullmatch(line)
        if free:
            actual.append(free[1])
        elif props:
            actual.append(props[1])
            extras = sorted(set(props[2].split(", ")) - ALLOWED_AXIOMS)
            if extras:
                faults.append(f"{props[1]}: " + ", ".join(extras))
        else:
            faults.append(line)
    if expected is not None and expected != actual:
        if set(expected) == set(actual):
            faults.append("Declaration sequence or multiplicity differs from the manifest")
        else:
            faults.append(f"Missing declarations: {sorted(set(expected) - set(actual))}")
            faults.append(f"Unexpected declarations: {sorted(set(actual) - set(expected))}")
    if audit.get("exit") != 0:
        faults.append(f"Audit command exited {audit.get('exit')}")
    return faults


def triage(doc, source_path=None, manifest=None):
    files = doc["files"]
    failed = {name: rec for name, rec in files.items() if not rec.get("passed")}
    direct = {name for name, rec in failed.items() if not rec.get("skipped_dependencies")}
    root_cache = {}
    def roots(name, stack=frozenset()):
        if name in root_cache:
            return root_cache[name]
        if name in stack:
            raise ValueError(f"Cycle in failure dependencies at {name}")
        if name in direct:
            return {name}
        if name not in failed:
            raise ValueError(f"Skipped dependency {name} is missing or marked as passed")
        result = {root for dep in failed[name]["skipped_dependencies"]
                  for root in roots(dep, stack | {name})}
        root_cache[name] = result
        return result

    blocked = {name: [] for name in direct}
    for name in sorted(set(failed) - direct):
        for root in roots(name):
            blocked[root].append(name)
    details = []
    for name in sorted(direct, key=lambda n: (-len(blocked[n]), n)):
        rec = failed[name]
        cmp = rec.get("compile", {})
        errs = diagnostics(cmp.get("output", ""))
        aud = rec.get("audit")
        if cmp.get("exit") is None:
            kind = "missing-compile-record"
        elif cmp["exit"] != 0:
            kind = "compile"
        elif cmp.get("output", "").strip():
            kind = "compiler-output"
        else:
            kind = "audit"
        local_match = None
        if source_path:
            local = source_path / name
            local_match = local.is_file() and hashlib.sha256(local.read_bytes()).hexdigest() == rec.get("sha256")
        faults = audit_details(aud, manifest.get(name) if manifest else None) if aud else []
        if kind == "audit" and not faults:
            faults = ["Inspect manifest names/order and full audit record" if aud else "Audit record absent"]
        details.append({"module": name, "classification": kind, "sha256": rec.get("sha256"),
                        "local_source_matches": local_match, "compile_exit": cmp.get("exit"),
                        "compile_command": cmp.get("command"), "diagnostics": errs,
                        "audit_exit": aud.get("exit") if aud else None, "audit_faults": faults,
                        "blocked": blocked[name]})
    return {"commit": doc["commit"], "formal_conjectures": doc.get("formal_conjectures"),
            "mathlib": doc.get("mathlib"), "lean": doc.get("lean", {}).get("output", "").strip(),
            "modules": len(files), "passed": len(files) - len(failed), "blocked": len(failed) - len(direct),
            "direct_failures": len(direct), "roots": details}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--member")
    parser.add_argument("--sources", type=Path)
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    report, source = read_receipt(args.receipt, args.member)
    manifest = json.loads(args.manifest.read_bytes()) if args.manifest else None
    parsed = triage(report, args.sources, manifest)
    parsed["receipt"] = source
    if args.json:
        print(json.dumps(parsed, ensure_ascii=False, indent=2))
        return
    print(f"{parsed['commit']}  passed {parsed['passed']}/{parsed['modules']}, "
          f"{parsed['direct_failures']} direct failures, {parsed['blocked']} dependency skips")
    for root in parsed["roots"]:
        print(f"\n{root['module']}  {root['classification']}  blocks {len(root['blocked'])}  sha256 {root['sha256']}")
        if args.sources:
            print(f"local source matches checked bytes: {root['local_source_matches']}")
        for diag in root["diagnostics"]:
            loc = f"{diag['file']}:{diag['line']}:{diag['column']}" if diag["file"] else root["module"]
            print(f"{loc}: {diag['severity']}: {diag['message']}")
        for fault in root["audit_faults"]:
            print(f"audit: {fault}")
        if root["blocked"]:
            print("blocked: " + ", ".join(root["blocked"]))


if __name__ == "__main__":
    main()
