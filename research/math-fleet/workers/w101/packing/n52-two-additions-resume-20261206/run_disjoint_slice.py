"""Run an independently auditable 32-domain slice with the original native solver."""
import argparse
import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile
import zipfile

P = pathlib.Path
INPUTS = ("base.cpp","driver.cpp","replay.cpp","audit.cpp","line_control.cpp",
          "seed.txt","domains.txt","verify.py","replay_run.py","chunk.py")

def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError("unexpected original launcher or verifier")
    return text.replace(old, new)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("original", type=P, help="byte-exact W101 archive for 2638 through 2669")
    parser.add_argument("start",type=int)
    parser.add_argument("output",type=P)
    args=parser.parse_args()
    first,last=args.start,args.start+32
    if first<0 or last>11791:
        raise ValueError("slice outside the original 11,791 oriented domains")
    data=args.original.read_bytes()
    git=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
    assert git=="dd1101e35293fb7edb58adc3fa12bab4ae65b0ee"
    output=args.output.resolve()
    output.mkdir(parents=True,exist_ok=True)
    target=output/f"w101-n52-isolated-{first}-{last-1}.zip"
    if target.exists():
        raise FileExistsError(target)
    # Keep originals and partial progress on disk if a genuinely positive
    # packing or an unresolved replay interrupts the usual negative audit.
    base=P(tempfile.mkdtemp(prefix=f"n52-{first}-",dir=output))
    print("native work directory",base,flush=True)
    with zipfile.ZipFile(args.original) as z:
        lines=z.read("SHA256SUMS").decode().splitlines()
        members={line.split(maxsplit=1)[1] for line in lines}
        assert members|{"SHA256SUMS"}==set(z.namelist()) and len(lines)==len(members)
        for line in lines:
            expected,name=line.split(maxsplit=1)
            assert hashlib.sha256(z.read(name)).hexdigest()==expected
        for name in INPUTS:
            (base/name).write_bytes(z.read(name))
    audit=(base/"audit.cpp").read_text()
    (base/"audit.cpp").write_text(replace_once(audit,"first<2638 || it->second.first>=2670",
        f"first<{first} || it->second.first>={last}"))
    verify=(base/"verify.py").read_text()
    anchor="prior=set(range(json.load(open('prior-summary.json'))['cumulative_completed']))"
    assert verify.count(anchor)==1
    verify=verify[:verify.index(anchor)]+f"""assert set(complete)==set(range({first},{last}))
assert not invalid and not pending
summary.pop('remaining_domains')
summary['interval_inclusive']=[{first},{last-1}]
summary['scope']='Independent interval only. No cumulative frontier is asserted.'
Path('summary.json').write_text(json.dumps(summary,indent=2)+'\\n')
print(json.dumps(summary))
"""
    (base/"verify.py").write_text(verify)
    launcher=(base/"chunk.py").read_text()
    start=launcher.index("prior=root/")
    stop=launcher.index("P('selected.json')",start)
    launcher=launcher[:start]+launcher[stop:]
    # The two audited range fields have already been specialized above.
    launcher="\n".join(l for l in launcher.split("\n") if not
        (l.startswith("P('audit.cpp').write_text") or l.startswith("P('verify.py').write_text")))
    launcher=replace_once(launcher,"P('/tmp/w101')","P("+repr(str(base))+")")
    launcher=replace_once(launcher,"P('/mnt/data')/f'w101-n52-domains-{start}-{end-1}-20261207.zip'",
        "P("+repr(str(target))+")")
    lines=launcher.splitlines(keepends=True)
    note=[i for i,l in enumerate(lines) if l.startswith("P('README.md').write_text")]
    assert len(note)==1
    lines[note[0]]="P('README.md').write_text(f'Original N52/198 solver and inventory, isolated ordinals [{start},{end}). Per-domain results only. No cumulative claim. See complete native outputs.\\n')\n"
    (base/"chunk.py").write_text("".join(lines))
    version=subprocess.check_output(["g++","--version"],text=True)
    (base/"compiler-version.txt").write_text(version)
    for stem in ("driver","replay","line_control"):
        with (base/(stem+".compile.err")).open("wb") as err:
            subprocess.run(["g++","-O3","-std=c++17",stem+".cpp","-o",stem],cwd=base,stderr=err,check=True)
    subprocess.run([sys.executable,"chunk.py",str(first)],cwd=base,check=True)
    with zipfile.ZipFile(target) as z:
        summary=json.loads(z.read("summary.json"))
        assert summary["completed_domains"]==list(range(first,last))
        assert "cumulative_completed" not in summary and "cumulative_excluded_frames" not in summary
        assert summary["pending_replays"]==[] and summary["initial_counts"]["solved"]==0
        assert summary["excluded_frames"]==summary["initial_counts"]["tried"]
        assert z.read("line_control.log").strip()==b"matched=1000 true=504 false=496"
        assert summary["control_cells"]==256
    raw=target.read_bytes()
    print(json.dumps({"archive":str(target),"sha256":hashlib.sha256(raw).hexdigest(),
          "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
          "compiler":version.splitlines()[0],"summary":summary}),flush=True)

if __name__=="__main__":
    main()
