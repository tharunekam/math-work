"""Retain smaller, typed arithmetic checkpoints for the two direct prime-61 arms."""
from pathlib import Path
import hashlib, json, re, sys

work = Path(sys.argv[1])
replay = json.loads((work / "bounded-stream.json").read_text())
prototype = (work / "lift-original.cjs").read_text()
inside = prototype.split(" const inner=`",1)[1].split("\nnamespace Checkpoints\n",1)[0]
inside = inside.replace("${finish(120000000)}","by\n      constructor\n      set_option maxRecDepth 32768 in\n        set_option maxHeartbeats 120000000 in decide +kernel")
inside += """
noncomputable section

"""
report = []
for row in replay["outputs"]:
    side = row["target"].rsplit(".",2)[1]
    original = work / ("bounded-"+side+".lean")
    data = original.read_bytes()
    assert hashlib.sha256(data).hexdigest()==row["source_sha256"]
    source = data.decode()
    begin = source.index("private def C (code : ℕ)")
    first = source.index("private def a0 :=",begin)
    witness = source.index("theorem witness :",first)
    terms=source[first:witness]
    matches=list(re.finditer(r"^private def a(\d+) := ([CM]) (0x[\da-f]+) (\[[^\]\n]*\])(?: (\[[^\]\n]*\]))?$",terms,re.M))
    assert len(matches)==row["checked_chunks"] and len(matches)==terms.count("private def a")
    for i,m in enumerate(matches):
        assert int(m[1])==i
        for ls,kind in [(m[4],"C"),(m[5],"M")]:
            if ls:
                for dep in re.findall(r"a(\d+)",ls):
                    assert int(dep)<i and matches[int(dep)][2]==kind
    def explicit_cut(m):
        zero = re.sub(r"a\d+",lambda d:"Z "+d[0],m[4])
        positive = re.sub(r"a\d+",lambda d:"P "+d[0],m[5]) if m[5] else None
        return f"private def a{m[1]} := {m[2]} {m[3]} {zero}" + ((" "+positive) if positive else "")
    terms = re.sub(matches[0].re,explicit_cut,terms)
    last=matches[-1]
    assert last[2]=="M"
    root="a"+last[1]+".proof"
    assert source[witness:].count(root)==1
    tail=source[witness:].replace(root,"(P a"+last[1]+").proof").replace("end MathFleet.W406.StreamSubtree","end\n\nend MathFleet.W406.StreamSubtree",1)
    out=source[:begin]+inside+terms+tail
    encoded=out.encode()
    assert len(encoded)<=524288
    (work/("lifted-"+side+".lean")).write_bytes(encoded)
    report.append(dict(target=row["target"],source_bytes=len(data),source_sha256=row["source_sha256"],bytes=len(encoded),sha256=hashlib.sha256(encoded).hexdigest(),blob=hashlib.sha1(b"blob "+str(len(encoded)).encode()+b"\0"+encoded).hexdigest(),nodes=row["nodes"],chunks=len(matches),zero_chunks=sum(m[2]=="C" for m in matches),max_local_nodes=row["max_local_nodes"]))
print(json.dumps(report,indent=2))
