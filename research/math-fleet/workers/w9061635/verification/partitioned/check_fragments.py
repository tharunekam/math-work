import hashlib
import json
import os
import shutil
import subprocess
import time

def build_leaf_modules(name, lo, hi, declarations, tasks, binary, env, hot, out):
    records = []
    for i in range(lo, hi):
        if tasks[i][-1] is not None:
            continue
        module = f"{name}Leaf{i}"
        src = module + ".lean"
        obj = module + ".olean"
        body = "prelude\nimport Tree\nnamespace SearchPartitions\n" + declarations[i] + "\nend SearchPartitions\n"
        digest = hashlib.sha256(body.encode()).hexdigest()
        sidecar = out / (module + ".json")
        data = json.loads(sidecar.read_text()) if sidecar.exists() else {}
        if data.get("sourceSHA256") == digest and (out / obj).exists():
            buf = (out / obj).read_bytes()
            if len(buf)>128 and buf.startswith(b"olean"+bytes([2])) and hashlib.sha256(buf).hexdigest()==data["objectSHA256"]:
                if hot != out:
                    shutil.copyfile(out / obj, hot / obj)
                records.append(data)
                continue
        (hot / src).write_text(body)
        if hot != out:
            (out / src).write_text(body)
        command = [str(binary), "-j1", "-DElab.async=false", "-M", "1200", "-o", obj, src]
        for attempt in range(4):
            start = time.monotonic()
            proc = subprocess.run(command, cwd=hot, env=env, capture_output=True, text=True)
            elapsed = round(time.monotonic()-start,3)
            if proc.returncode == 0:
                buf=(hot / obj).read_bytes()
                if len(buf)<128 or not buf.startswith(b"olean"+bytes([2])):
                    raise IOError("invalid Lean object for "+module)
                if hot != out:
                    (out / obj).write_bytes(buf)
                assert hashlib.sha256((out/obj).read_bytes()).digest()==hashlib.sha256(buf).digest()
                data = {"name":module, "node":i, "candidateMultiples":tasks[i][3], "command":command, "workDirectory":str(hot), "sourceSHA256":digest, "objectSHA256":hashlib.sha256(buf).hexdigest(), "objectBytes":len(buf), "stdout":proc.stdout+proc.stderr, "elapsedSeconds":elapsed, "exitCode":0}
                tmp=sidecar.with_suffix(".tmp"); tmp.write_text(json.dumps(data)+"\n"); tmp.replace(sidecar)
                records.append(data)
                print(module,tasks[i][3],elapsed,flush=True)
                break
            print("failed isolated leaf",module,proc.returncode,proc.stdout,proc.stderr,flush=True)
            if proc.returncode!=-9 or attempt==3:
                raise RuntimeError("isolated "+module+" failed")
            time.sleep(5)
    return records
