#!/usr/bin/env python3
"""Run a public mathematical program via the official Magma calculator.

Endpoint/payload are published by https://magma-maths.org/calc/.
This records external computation, never a Lean or LefttoSolve checker pass.
"""
from pathlib import Path
import argparse, json, subprocess, sys, hashlib, datetime
parser=argparse.ArgumentParser()
parser.add_argument("source", type=Path)
parser.add_argument("--output", type=Path)
a=parser.parse_args()
code=a.source.read_text()
request_path=(a.output or a.source.with_suffix(".response.json")).with_suffix(".request.json")
request_path.write_text(json.dumps({"source_path":str(a.source),"source_sha256":hashlib.sha256(code.encode()).hexdigest(),"code":code,"requested_at":datetime.datetime.now(datetime.timezone.utc).isoformat()},indent=2)+"\n")
r=subprocess.run(["curl","-sS","--max-time","330","-X","POST",
 "https://calculator.magma-maths.org/execute","-H","Content-Type: application/json",
 "--data-binary","@-"],input=json.dumps({"code":code}),capture_output=True,text=True)
out=a.output or a.source.with_suffix(".response.json")
out.write_text(r.stdout)
if r.returncode:
 print("Transport error",r.returncode,file=sys.stderr);sys.exit(1)
try:d=json.loads(r.stdout)
except json.JSONDecodeError:
 print("Non-JSON response saved",file=sys.stderr);sys.exit(1)
print(d.get("stdout",""))
print(json.dumps({k:d.get(k) for k in ["success","exit_code","truncated","magma","warnings","error"]}))
if not d.get("success") or d.get("truncated") or any(s in d.get("stdout","") for s in ["Runtime error", "User error", "Syntax error"]):sys.exit(2)
