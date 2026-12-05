"""Verify one immutable W67 request. Run from the four checked-out/staged directories."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def under(parent, relative):
    path = (parent / relative).resolve()
    require(path.is_relative_to(parent) and path != parent, f"Path outside {parent}: {relative}")
    return path


def verified_source(parent, relative, out):
    source = under(parent, relative)
    data = source.read_bytes()
    with (out / "sources.sha256").open("a") as manifest:
        print(hashlib.sha256(data).hexdigest(), relative, file=manifest)
    return data


def run(out, label, cwd, args):
    command = list(map(str, args))
    (out / f"{label}.command.json").write_text(json.dumps({"cwd": str(cwd), "argv": command}) + "\n")
    with (out / f"{label}.stdout").open("wb") as stdout, (out / f"{label}.stderr").open("wb") as stderr:
        result = subprocess.run(command, cwd=cwd, stdout=stdout, stderr=stderr)
    (out / f"{label}.exit").write_text(f"{result.returncode}\n")
    require(result.returncode == 0, f"{label} exited {result.returncode}. See the archived diagnostics.")


def no_placeholders(source):
    # Ignore text inside Lean documentation, nested block comments, line comments and strings.
    tokens = re.compile(r'--[^\n]*|/-|-/|"(?:\\.|[^"\\])*"|[\w\']+|.', re.S)
    block_delimiter = re.compile(r"/-|-/")
    i = depth = 0
    while i < len(source):
        if depth:
            marker = block_delimiter.search(source, i)
            require(marker is not None, "Unterminated Lean block comment")
            i = marker.end()
            depth += 1 if marker.group() == "/-" else -1
            continue
        token = tokens.match(source, i)
        word = token.group()
        if word == "/-":
            depth = 1
        # Lean also accepts `constant` as a local identifier in a proof.
        line_prefix = source[source.rfind("\n", 0, i) + 1:i].strip()
        field_type = re.match(r"\s*:", source[token.end():]) if word == "constant" else None
        declaration = word == "constant" and line_prefix in {"", "private", "protected"} and not field_type
        require(not declaration and word not in {"sorry", "admit", "sorryAx", "axiom", "native_decide"},
                f"Forbidden proof placeholder, axiom or tactic: {word}")
        i = token.end()


def archive_oleans(compiler, build, modules, out):
    """Archive only compiled helper modules named in the immutable request."""
    import tarfile
    def digest(path):
        with path.open("rb") as stream:
            return hashlib.file_digest(stream, "sha256").hexdigest()

    (out / "compiler.sha256").write_text(digest(Path(compiler).resolve()) + "\n")
    archive = out / "oleans.tar.gz"
    checksums = []
    with tarfile.open(archive, "w:gz", compresslevel=3) as bundle:
        for module in sorted(modules):
            name = module.replace(".", "/") + ".olean"
            path = under(build, name)
            require(path.is_file(), f"Missing compiled module: {name}")
            checksums.append(f"{digest(path)}  {name}")
            bundle.add(path, arcname=name, recursive=False)
    (out / "oleans.sha256").write_text("\n".join(checksums) + "\n")
    (out / "archive.sha256").write_text(f"{digest(archive)}  {archive.name}\n")


def check_helpers(request, source_dir, upstream, formal, out):
    modules = request["helpers"]
    require(modules and request["imports"], "List the helper modules and their pinned dependencies")
    merged = ("OMAStatements", "OMAReductions")
    if any(module.split(".")[0] in merged for module in request["imports"]):
        # Match tools/check.sh's library settings for historical merged sources.
        with (formal / "lakefile.toml").open("a") as f:
            for library in merged:
                (formal / library).mkdir(exist_ok=True)
                print(f'\n[[lean_lib]]\nname = "{library}"\nglobs = ["{library}.+"]\n'
                      'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }', file=f)
    for i, module in enumerate(request["imports"]):
        require(module.split(".")[0] in (*merged, "Mathlib", "FormalConjectures",
                "FormalConjecturesForMathlib", "FormalConjecturesUtil"), f"Unexpected dependency: {module}")
        if module.split(".")[0] in merged:
            run(out, f"stage-{i}", formal, ["lean", "--run", upstream / "tools/oma_stage.lean", upstream, module])
        # The cache already supplies Mathlib itself and all its submodules.
        if module.split(".")[0] != "Mathlib":
            # Lake's dotted CLI name parser can treat a numeric component (e.g.
            # ErdosProblems.712) as a numeric Name rather than the string
            # module component written «712» in Lean. The actual .lean source
            # path selects the module via Lake's findModuleBySrc? instead.
            relative = Path(*module.split(".")).with_suffix(".lean")
            candidate = under(formal, relative)
            target = relative.as_posix() if candidate.is_file() else module
            run(out, f"build-{i}", formal, ["timeout", "3000", "lake", "build", target])

    imports, names, failures = [], [], []
    seen = set()
    for i, helper in enumerate(modules):
        module = helper["module"]
        require(re.fullmatch(r"FleetHelpers(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module), f"Invalid helper module: {module}")
        require(module not in seen and helper["exports"], f"Repeated or empty helper entry: {module}")
        seen.add(module)
        filename = module.replace(".", "/") + ".lean"
        source = helper.get("source", filename)
        data = verified_source(source_dir, source, out)
        if "git_blob" in helper:
            framed = b"blob " + str(len(data)).encode() + b"\0" + data
            require(hashlib.sha1(framed).hexdigest() == helper["git_blob"], f"Source changed: {source}")
        no_placeholders(data.decode())
        path = formal / filename
        path.parent.mkdir(parents=True, exist_ok=True)
        require(not path.exists(), f"Helper would overwrite {path}")
        path.write_bytes(data)
        compiled = (formal / ".lake/build/lib/lean" / filename).with_suffix(".olean")
        compiled.parent.mkdir(parents=True, exist_ok=True)
        try:
            run(out, f"helper-{i}", formal,
                ["lake", "env", "lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", "-o", compiled, filename])
        except ValueError as exc:
            failures.append({"module": module, "diagnostic": str(exc)})
            continue
        imports.append(module)
        for name in helper["exports"]:
            require(all(s.isidentifier() for s in name.split(".")) and name not in names,
                    f"Duplicate or invalid exported declaration: {name}")
            names.append(name)

    audit = formal / "W67HelperAudit.lean"
    require(not audit.exists(), f"Refusing to overwrite {audit}")
    lines = [f"import {m}" for m in imports] + [f"#print axioms _root_.{n}" for n in names]
    audit.write_text("\n".join(lines) + "\n")
    shutil.copyfile(audit, out / audit.name)
    run(out, "helper-axioms", formal, ["lake", "env", "lean", "--json", audit.name])
    messages = [json.loads(line) for line in (out / "helper-axioms.stdout").read_text().splitlines() if line]
    for line, name in enumerate(names, len(imports) + 1):
        reports = [m["data"].strip() for m in messages if m.get("severity") == "information"
                   and m.get("fileName") == audit.name and m.get("pos", {}).get("line") == line
                   and m.get("pos", {}).get("column") == 0]
        require(len(reports) == 1, f"Missing or ambiguous axiom report for {name}")
        if reports[0] == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]*)\]", reports[0])
        require(match, f"Unexpected axiom report for {name}: {reports[0]}")
        axioms = {a.strip() for a in match[1].split(",")}
        require(axioms <= {"propext", "Classical.choice", "Quot.sound"}, f"{name} uses {axioms}")
    summary = {"mode": "helpers", "verified_exports": names, "compiled_modules": imports,
               "failed_modules": failures}
    (out / "helper-results.json").write_text(json.dumps(summary, indent=2) + "\n")
    if request.get("archive_oleans"):
        archive_oleans(shutil.which("lean"), formal / ".lake/build/lib/lean", imports, out)
    require(not failures, f"{len(failures)} helper modules failed; see helper-results.json and per-module diagnostics")
    return summary


def check_final(request, source_dir, upstream, formal, out):
    proof = request["proof"]
    require(re.fullmatch(r"proofs/[A-Za-z0-9_.'-]+\.lean", proof), f"Invalid proof path: {proof}")
    proof_path = upstream / proof
    data = verified_source(source_dir, proof, out)
    proof_path.parent.mkdir(exist_ok=True)
    proof_path.write_bytes(data)
    os.environ["OMA_FC"] = str(formal)
    run(out, "official-lint", upstream, ["python3", "-I", "tools/lint.py", proof, "data/catalog.json"])
    lint = json.loads((out / "official-lint.stdout").read_text())
    require(lint.get("ok") is True and lint.get("file") == proof, "Lint did not identify the requested proof")
    run(out, "official-check", upstream, ["tools/check.sh", proof, out / "verdict.json"])
    result = json.loads((out / "verdict.json").read_text())
    require(result.get("ok") is True and result.get("verdict") == "accepted" and
            all(result.get(k) == lint[k] for k in ("file", "theorem", "target", "polarity")),
            "The official verdict did not accept the linted theorem")
    require(proof_path.read_bytes() == data, "Proof source changed during verification")
    return {"mode": "final", "file": proof, "theorem": result["theorem"], "target": result["target"]}


def verify_requested_environment(request, out):
    expected = request.get("expected_environment")
    if expected is None:
        return
    for field, filename in (("upstream", "upstream-commit.txt"),
                            ("formal_conjectures", "formal-commit.txt"),
                            ("mathlib", "mathlib-commit.txt")):
        require((out / filename).read_text().strip() == expected[field], f"Unexpected {field} commit")
    require(expected["lean_commit"] in (out / "lean-version.txt").read_text(), "Unexpected Lean compiler")

def main():
    worker, upstream, formal, out = map(lambda p: Path(p).resolve(), sys.argv[1:])
    request = json.loads((worker / "hosted-check/request.json").read_text())
    verify_requested_environment(request, out)
    source_dir = under(worker, request["source_dir"])
    mode = request["mode"]
    require(mode in {"helpers", "final"}, f"Unknown request mode: {mode}")
    result = (check_helpers if mode == "helpers" else check_final)(request, source_dir, upstream, formal, out)
    (out / "completed.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
