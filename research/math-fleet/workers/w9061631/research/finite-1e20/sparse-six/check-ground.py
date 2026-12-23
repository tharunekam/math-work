"""Run every generated closed assertion with the pinned Lean compiler."""
import concurrent.futures,json,os,pathlib,subprocess,sys,time
out=pathlib.Path(sys.argv[1]).resolve();lean=str(pathlib.Path(sys.argv[2]).resolve());receipt=pathlib.Path(sys.argv[3]).resolve()
receipt.mkdir(parents=True,exist_ok=True)
env=dict(os.environ);env["LEAN_PATH"]=str(out)+(os.pathsep+env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
def run(label,cmd,timeout):
    start=time.monotonic()
    with (receipt/(label+".stdout")).open("wb") as stdout,(receipt/(label+".stderr")).open("wb") as stderr:
        try:
            result=subprocess.run(cmd,cwd=out,env=env,stdout=stdout,stderr=stderr,timeout=timeout)
            code=result.returncode
        except subprocess.TimeoutExpired:
            code=124
    duration=round(time.monotonic()-start,3)
    d={"command":cmd,"cwd":str(out),"exit":code,"seconds":duration}
    (receipt/(label+".json")).write_text(json.dumps(d,indent=2)+"\n")
    stream=(receipt/(label+".stdout")).read_text(errors="replace")+(receipt/(label+".stderr")).read_text(errors="replace")
    if code:print(label,code,duration,stream[:5000],flush=True)
    else:print(label,code,duration,flush=True)
    return code,stream
prefix=[lean,"-j1","-M2200","-DwarningAsError=true"]
code,definitions=run("definitions",prefix+["-o","KeyedNumerical.olean","KeyedNumerical.lean"],480)
if code:raise SystemExit(code)
assert "SierpinskiSparseEntries.sound" in definitions and not any(x in definitions for x in ["sorryAx","Lean.trustCompiler","Lean.ofReduceBool"]),definitions
plan=json.loads((out/"plan.json").read_text()); (receipt/"plan.json").write_text(json.dumps(plan,indent=2)+"\n")
def prove(row):
    file=row["file"];name=file[:-5]
    code,s=run(name,prefix+[file],420)
    axioms_ok=all("NumericalReceipt."+key in s for key in row["assertions"]) and not any(x in s for x in ["sorryAx","Lean.ofReduceBool","Lean.trustCompiler"])
    return {**row,"exit":code,"axiomsMatched":axioms_ok}
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    results=list(pool.map(prove,plan))
(receipt/"all-results.json").write_text(json.dumps(results,indent=2)+"\n")
count=sum(len(r["assertions"]) for r in results if r["exit"]==0 and r["axiomsMatched"]);print(f"{count} of 174 closed assertions verified",flush=True)
assert count==174
