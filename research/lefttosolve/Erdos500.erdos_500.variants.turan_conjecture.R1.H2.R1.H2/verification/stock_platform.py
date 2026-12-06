"""Run the unchanged OMA checker with native Lean and Git Bash on Windows.

This module prepares paths and process streams only. The caller binds the exact
Git refs, fork diff, proof bytes, checker inputs, package revisions and verdict.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys

ADAPTER = "64de25ff013aac0b6665f8aed66f55c28ecd25f1"
TESTS = "9b47128c57cb0edbbdf6d3388f5d8e044ee12d43"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
GIT_OPTIONS = ["-c", "core.autocrlf=false", "-c", "core.longpaths=true"]
CASES = {"isolated_utf8", "unicode_lf", "binary_untouched", "binary_stdin",
         "text_stdin_lf_policy", "command_argv", "exit_status", "script_mode"}
_PROLOGUE = r'''set -euo pipefail
export PATH="$(cygpath -u "$W390_STOCK_BIN"):/usr/bin:$PATH"
unset LEAN_PATH MSYS_NO_PATHCONV MSYS2_ARG_CONV_EXCL MSYS2_ENV_CONV_EXCL
export OMA_FC="$(cygpath -m "$W390_STOCK_PROJECT")"
'''
_SMOKE = r'''chmod +x "$(cygpath -u "$W390_STOCK_BIN")/python3"
[[ "$(command -v python3)" == "$(cygpath -u "$W390_STOCK_BIN")/python3" ]]
[[ "$(python3 -I -c 'print("OMA_FIELD")')" == OMA_FIELD ]]
timeout --version | grep -F 'GNU coreutils' > /dev/null
for tool in tar cp find; do command -v "$tool" > /dev/null; done
root="$(cd "$W390_STOCK_CHECKER" && pwd)"
cd "$OMA_FC"
python3 -I -c 'import os; assert os.path.samefile("'"$root"'/data/catalog.json", os.environ["W390_STOCK_CATALOG"])'
printf '%s\0' "$root/data/catalog.json" | python3 -I -c 'import os,sys; a=sys.stdin.buffer.read().split(b"\0"); assert len(a)==2 and not a[1] and os.path.samefile(os.fsdecode(a[0]),os.environ["W390_STOCK_CATALOG"])'
lean --version
'''
_LAUNCH = r'''exec bash tools/check.sh "$1" "$2"'''

def _bytes(command, *, env=None, cwd=None, timeout=60):
    return subprocess.run(command, cwd=cwd, env=env, timeout=timeout,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)

def _require(proc, operation):
    if proc.returncode:
        raise RuntimeError(f"{operation} failed ({proc.returncode}): "
                           + proc.stderr.decode("utf-8", errors="replace")[-3000:])

def _bound(path, expected, expected_sha256):
    data = path.read_bytes()
    oid = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    digest = hashlib.sha256(data).hexdigest()
    if oid != expected or digest != expected_sha256:
        raise ValueError(f"{path.name}: unexpected Git blob or SHA256 digest")
    return digest

def _windows():
    if os.name != "nt":
        raise OSError("this stock platform requires a native Windows process")

def _drive(path):
    drive = Path(path).resolve().drive
    if len(drive) != 2 or not drive[0].isalpha() or drive[1] != ":":
        raise ValueError(f"stock workspace must be on a local Windows drive: {path}")
    return drive.upper()

def same_drive(*paths):
    """Call before adding the worktree; place tempfile roots beside the receipt."""
    if len({_drive(p) for p in paths}) != 1:
        raise ValueError("checker, formal project, scratch and receipt must share one drive")

def _junction(link, target, *, allow_existing):
    link, target = Path(link).absolute(), Path(target).resolve(strict=True)
    if os.path.lexists(link) and not allow_existing:
        raise FileExistsError(link)
    if not os.path.lexists(link):
        env = dict(os.environ, W390_JUNCTION_LINK=str(link), W390_JUNCTION_TARGET=str(target))
        ps = Path(env["SystemRoot"]) / "System32/WindowsPowerShell/v1.0/powershell.exe"
        p = _bytes([str(ps), "-NoProfile", "-NonInteractive", "-Command",
                    "$ErrorActionPreference='Stop'; New-Item -ItemType Junction "
                    "-Path $env:W390_JUNCTION_LINK -Target $env:W390_JUNCTION_TARGET | Out-Null"], env=env)
        _require(p, "creating a directory junction")
    if not os.path.samefile(link, target):
        raise ValueError(f"existing path does not resolve to the expected target: {link}")

def link_packages(package_source, private_link):
    """Replace directory os.symlink on Windows; private .lake/build stays separate."""
    _windows()
    _junction(private_link, package_source, allow_existing=False)

def unlink_packages(private_link, package_source):
    """Remove only our verified junction before git worktree remove."""
    _windows()
    link = Path(private_link)
    if not os.path.lexists(link):
        return
    if os.lstat(link).st_reparse_tag != stat.IO_REPARSE_TAG_MOUNT_POINT or not os.path.samefile(link, package_source):
        raise ValueError("refusing to remove a nonmatching packages junction")
    link.rmdir()

def _git_bash():
    git = shutil.which("git")
    if not git:
        raise FileNotFoundError("native Git for Windows")
    p = _bytes([git, "--exec-path"])
    _require(p, "resolving Git for Windows")
    for directory in (Path(git).resolve(), Path(p.stdout.decode("utf-8").strip()).resolve()):
        for parent in directory.parents:
            bash = parent / "bin/bash.exe"
            usr = parent / "usr/bin"
            if bash.is_file() and all((usr / (cmd + ".exe")).is_file()
                                      for cmd in ("cygpath", "timeout", "find", "cp", "tar")):
                return bash
    raise FileNotFoundError("Git for Windows Bash and its GNU utilities")

def windows_stock(checker, project, evidence, out, proof, env, *, timeout=3300):
    """Return (CompletedProcess[str], platform checks). Never interpret the verdict.

    evidence is the verification directory containing the two pinned Python
    adapter files. out is a fresh per-run result directory. project is a fresh
    pinned formal worktree, with linked packages and its own build directory.
    """
    _windows()
    checker, project, evidence, out = (Path(p).resolve() for p in (checker, project, evidence, out))
    same_drive(checker, project, out)
    if not isinstance(proof, str) or not proof.startswith("proofs/") or "\\" in proof:
        raise ValueError("expected the literal POSIX proof path from the authenticated binding")
    catalog = checker / "data/catalog.json"
    if not catalog.is_file() or not (checker / "tools/check.sh").is_file():
        raise FileNotFoundError("missing stock checker or catalog")
    adapter, tests = evidence / "stock_python_adapter.py", evidence / "check_stock_python_adapter.py"
    adapter_hash = _bound(adapter, ADAPTER, "dd850da7c8f3f5da7355c4ee3038c4a99a6b48d6779f71c4b3725f832f9a6dcd")
    test_hash = _bound(tests, TESTS, "c5fea6a25000a368c6940d4f70bec11f82ba2ba187d17b476cd75f67701ba530")
    platform = out / "stock-platform"
    bin_dir = platform / "bin"
    bin_dir.mkdir(parents=True, exist_ok=False)
    shim = bin_dir / "python3"
    shim.write_bytes(b'#!/usr/bin/env bash\nexec "$W390_STOCK_NATIVE_PYTHON" -I -X utf8 "$W390_STOCK_PYTHON_ADAPTER" "$@"\n')
    fixture = _bytes([sys.executable, "-I", "-X", "utf8", str(tests), str(adapter)], timeout=120)
    (platform / "adapter-tests.stdout").write_bytes(fixture.stdout)
    (platform / "adapter-tests.stderr").write_bytes(fixture.stderr)
    _require(fixture, "stock adapter tests")
    fixture_record = json.loads(fixture.stdout)
    passed = fixture_record["passed"]
    if (not isinstance(passed, list) or len(passed) != len(CASES) or set(passed) != CASES
            or fixture_record["adapter_sha256"] != adapter_hash or fixture_record["platform"] != "win32"):
        raise ValueError("Windows did not complete all pinned adapter cases")
    root = Path(_drive(checker) + "/")
    _junction(root / root.drive[0].lower(), root, allow_existing=True)
    bash = _git_bash()
    child = dict(env, W390_STOCK_BIN=bin_dir.as_posix(),
                 W390_STOCK_NATIVE_PYTHON=Path(sys.executable).resolve().as_posix(),
                 W390_STOCK_PYTHON_ADAPTER=adapter.as_posix(), W390_STOCK_CHECKER=checker.as_posix(),
                 W390_STOCK_PROJECT=project.as_posix(), W390_STOCK_CATALOG=catalog.as_posix())
    prefix = [str(bash), "--noprofile", "--norc", "-c"]
    smoke = _bytes(prefix + [_PROLOGUE + _SMOKE], cwd=checker, env=child, timeout=90)
    (platform / "smoke.stdout").write_bytes(smoke.stdout)
    (platform / "smoke.stderr").write_bytes(smoke.stderr)
    _require(smoke, "Git Bash, Python and stock path checks")
    version = smoke.stdout.decode("utf-8").strip()
    if "version 4.33.1" not in version or LEAN not in version or "windows" not in version.lower():
        raise RuntimeError(f"unexpected native Lean: {version}")
    command = ["bash", "tools/check.sh", proof, (out / "verdict.json").as_posix()]
    r = _bytes(prefix + [_PROLOGUE + _LAUNCH, "w390-stock", command[2], command[3]],
               cwd=checker, env=child, timeout=timeout)
    (platform / "checker.stdout").write_bytes(r.stdout)
    (platform / "checker.stderr").write_bytes(r.stderr)
    report = dict(adapter_git=ADAPTER, adapter_sha256=adapter_hash, test_git=TESTS,
                  test_sha256=test_hash, fixture_exit=fixture.returncode,
                  fixtures=fixture_record, smoke_exit=smoke.returncode,
                  lean=version, bash=str(bash), command=command, checkout_drive=root.drive,
                  stdout_sha256=hashlib.sha256(r.stdout).hexdigest(),
                  stderr_sha256=hashlib.sha256(r.stderr).hexdigest())
    return subprocess.CompletedProcess(command, r.returncode, r.stdout.decode("utf-8"),
                                       r.stderr.decode("utf-8")), report
