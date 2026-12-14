from pathlib import Path
import hashlib, json, os, signal, subprocess, sys, time
module = sys.argv[1]
label = sys.argv[2]
root = Path(os.environ["B74A_RUNTIME"])
outdir = root / "proof-checks"
outdir.mkdir(exist_ok=True)
def bound_file(path):
    b = path.read_bytes()
    return {"path": str(path), "bytes": len(b), "sha256": hashlib.sha256(b).hexdigest(), "git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + bytes([0]) + b).hexdigest()}
inputs = [Path("GPathKernel.lean")] + sorted(Path("E128SessionB74a/GPath").glob("*.lean")) + sorted(Path(".").glob("E128*Guard.lean"))
outputs = [Path(".lake/build/lib/lean/GPathKernel.olean")] + sorted(Path(".lake/build/lib/lean/E128SessionB74a/GPath").glob("*.olean")) + sorted(Path(".lake/build/lib/lean").glob("E128*Guard.olean"))
command = ["lake", "env", "leanchecker", "-v", "--fresh", module]
guard = os.environ.get("OMA_NO_LOCAL_CHECKS")
record = {"command": command, "cwd": os.getcwd(), "module": module, "OMA_NO_LOCAL_CHECKS": guard, "sources_before": [bound_file(p) for p in inputs], "objects_before": [bound_file(p) for p in outputs], "lean_version": subprocess.run(["lean", "--version"], capture_output=True, text=True, timeout=10).stdout.strip(), "compiler": bound_file(root / "lean-4.33.1-linux/bin/lean"), "kernel_checker": bound_file(root / "lean-4.33.1-linux/bin/leanchecker")}
if guard:
    record.update({"exit_code": None, "blocked": "OMA_NO_LOCAL_CHECKS is set; local replay not run"})
else:
    started = time.time()
    stdout_path = outdir / (label + ".stdout")
    stderr_path = outdir / (label + ".stderr")
    with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
        proc = subprocess.Popen(command, stdout=stdout, stderr=stderr, start_new_session=True)
        print(json.dumps({"started": True, "pid": proc.pid, "command": command}), flush=True)
        timed_out = False
        try:
            exit_code = proc.wait(timeout=900)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(proc.pid, signal.SIGKILL)
            exit_code = proc.wait()
    record.update({"exit_code": exit_code, "timed_out": timed_out, "seconds": time.time() - started, "stdout_file": bound_file(stdout_path), "stderr_file": bound_file(stderr_path), "sources_after": [bound_file(p) for p in inputs], "objects_after": [bound_file(p) for p in outputs]})
    record["source_and_object_bindings_unchanged"] = record["sources_before"] == record["sources_after"] and record["objects_before"] == record["objects_after"]
(outdir / (label + ".json")).write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record, indent=2), flush=True)
