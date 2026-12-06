"""Localize an observed SmallWheel interpreter-memory failure on the same Linux runner."""
import importlib.util
import hashlib
import json
from pathlib import Path
import os
import re
import subprocess
import time

SPEC = importlib.util.spec_from_file_location("pilot", Path(__file__).with_name("check_anchor.py"))
pilot = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(pilot)
RESULT = pilot.results
FORMAL = pilot.fac
WHEEL = Path(__file__).with_name("SmallWheel.lean")
SIG = "excessive memory consumption detected at 'interpreter'"


def dsha(data):
    return hashlib.sha256(data).hexdigest()


def instrument(text):
    lines = text.splitlines(keepends=True)
    changed = []
    before = ("private def eligibleDivisors", "private def spread :", "private def checkPacket", "private theorem direct_correct",
              "theorem direct_correct", "def prime (n", "private def tinyPacket")
    after = ("end MSLReuse_ColtonSieve", "end ColtonPop", "end WheelTableA10425")
    def mark(label):
        return '\n#eval do\n  let channel ← IO.getStderr\n  channel.putStrLn "' + label + '"\n  channel.flush\n\n'
    for i, line in enumerate(lines, 1):
        if line.startswith(before):
            insert = len(changed)
            if changed and changed[-1].rstrip().endswith("-/"):
                j = len(changed)-1
                while j >= 0 and "/-" not in changed[j]:
                    j -= 1
                if j >= 0:
                    insert = j
            changed.insert(insert, mark("W854-wheel-before-" + str(i) + "-" + line.split("(")[0].strip()[:52]))
        changed.append(line)
        if (line.startswith(after) or ("smallDivisors_eq :" in line and "decide +kernel" in line)
                or re.match(r"^private def [pot][0-9]+ : PLift", line)
                or re.match(r"^private theorem (packets_ok|offsets_ok|tiny_ok)", line)):
            changed.append(mark("W854-wheel-after-" + str(i) + "-" + line.split(":")[0].strip()[:52]))
    return "".join(changed)


def sample(pid):
    raw = subprocess.run(["ps","-e","-o","pid=,ppid=,rss=,comm="], text=True, capture_output=True, check=True)
    rows = []
    for line in raw.stdout.splitlines():
        fields = line.split(None, 3)
        if len(fields) == 4:
            rows.append((int(fields[0]),int(fields[1]),int(fields[2]),fields[3]))
    seen = {pid}
    while True:
        children = {p for p,pp,_,_ in rows if pp in seen}
        if children <= seen:
            break
        seen |= children
    owned = [{"pid":p,"parent":pp,"rss_kib":rss,"name":cmd} for p,pp,rss,cmd in rows if p in seen]
    cgroup = {}
    for f in ("memory.current","memory.max","memory.events"):
        path = Path("/sys/fs/cgroup") / f
        if path.is_file():
            cgroup[f] = path.read_text().strip()
    return {"processes":owned, "cgroup":cgroup}


def check(label, source):
    dest = FORMAL / (label + ".lean")
    dest.write_bytes(source)
    command = ["lake","env","lean","-j1","-M","5200","--json","-o",str(FORMAL/(label+".olean")),dest.name]
    begin = time.monotonic()
    out,err = RESULT/(label+".stdout"), RESULT/(label+".stderr")
    samples = []
    timed_out = False
    with out.open("wb") as fo, err.open("wb") as fe:
        proc = subprocess.Popen(command,cwd=FORMAL,stdout=fo,stderr=fe)
        while proc.poll() is None:
            row = sample(proc.pid)
            row["seconds"] = round(time.monotonic()-begin,3)
            samples.append(row)
            if time.monotonic()-begin >= 600:
                timed_out = True
                proc.terminate()
                try:
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
                break
            time.sleep(1)
    stdout = out.read_text(encoding="utf-8",errors="replace")
    stderr = err.read_text(encoding="utf-8",errors="replace")
    return {"command":command,"timed_out":timed_out,"exit":proc.returncode,"seconds":round(time.monotonic()-begin,3),
            "source_sha256":dsha(source),"stdout":stdout,"stderr":stderr,"samples":samples,
            "max_observed_lean_kib":max((p["rss_kib"] for r in samples for p in r["processes"]
                                          if p["name"]=="lean"), default=None),
            "markers":[l for l in stderr.splitlines() if "W854-wheel-" in l]}


def main():
    name = os.environ["GITHUB_RUN_ID"]+"-"+os.environ["GITHUB_RUN_ATTEMPT"]+"-SmallWheel.json"
    original = RESULT/name
    if not original.exists():
        return
    receipt = json.loads(original.read_text(encoding="utf-8"))
    if receipt["exit"] not in (134,-6) or SIG not in receipt["stderr"]:
        return
    src = WHEEL.read_bytes()
    if dsha(src) != receipt["source_sha256"]:
        raise RuntimeError("Sequential replay input differs from the failed compiler input")
    report = {"original":receipt,"observation":"Original integration used its two-worker modular scheduler.",
              "serial":check("WheelSequential",src)}
    pilot.preserve("smallwheel-memory-sequential", report)
    if report["serial"]["exit"] in (134,-6) and SIG in report["serial"]["stderr"]:
        probe = check("WheelProfile",instrument(src.decode("utf-8")).encode("utf-8"))
        pilot.preserve("smallwheel-memory-location", {"original":receipt, "sequential":report["serial"], "profile":probe,
                        "scope":"Instrumentation changes only diagnostic output commands. The prior successful marker bounds the failure region."})
        fallback = Path(__file__).with_name("wheel-blocks") / "SmallWheel.lean"
        smaller = fallback.read_bytes()
        if dsha(smaller) != "ddc61d05ac4eb023a636068796a83ceb2b3de6617d0456f09be0cf6499c7f638":
            raise RuntimeError("Unexpected fallback proof-block source")
        retry = check("WheelSmallerBlocks", smaller)
        pilot.preserve("smallwheel-memory-smaller-blocks", {"original":receipt, "smaller_blocks":retry,
                       "scope":"The 93 packets, 1480 offsets and 3840 small ranks are identical; the finite reflection groups have half as many entries."})


if __name__ == "__main__":
    main()
