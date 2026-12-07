"""Check the previously unclassified scale-33 extension of the ten-domino square atlas."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
SOURCE="970156b34bc926a6c931ff93792afbefb783824d"

def checked_replace(src, old, new):
    if src.count(old)!=1:
        raise ValueError("unexpected pinned source")
    return src.replace(old,new)

def render(raw):
    raw=checked_replace(raw,"parity(used)&&parity(full^used)","parity(used)")
    raw=checked_replace(raw,"for(int i=next;i<=high;++i)enumerate","for(int i=next;i<high;++i)enumerate")
    raw=checked_replace(raw,"count+1,area+2*i*i,i);","count+1,area+2*i*i,std::max(largest,i));")
    raw=checked_replace(raw,"d.enumerate(0,1,0,0,0);","d.enumerate(Mask{1}<<(d.high-1),1,1,2*d.high*d.high,d.high);")
    return raw

def read_squares(output, high):
    squares=[]
    partials=[]
    summary=None
    for line in output.splitlines():
        words=line.split()
        if not words:continue
        if words[0]=="partial":
            partials.append(words[1:])
        elif words[0]=="summary":
            summary=list(map(int,words[1:]))
        elif words[0]=="square":
            mask,side=int(words[1],16),int(words[2])
            tiles=[list(map(int,w.split(","))) for w in words[3:]]
            cells=bytearray(side*side)
            assert mask.bit_length()==high and len(tiles)<=10
            assert sum(1<<(k-1) for k,x,y,a,b in tiles)==mask
            for k,x,y,a,b in tiles:
                assert sorted([a,b])==[k,2*k] and min(x,y)>=0 and x+a<=side and y+b<=side
                for yy in range(y,y+b):
                    i=yy*side+x
                    assert not any(cells[i:i+a])
                    cells[i:i+a]=bytes([1])*a
            assert all(cells)
            squares.append({"mask":format(mask,"x"),"side":side,"tiles":tiles})
    assert summary and summary[0:2]==[high,10] and summary[-2:]==[len(partials),len(squares)]
    return {"summary":summary,"squares":squares,"partials":partials}

def main(outdir):
    outdir.mkdir(parents=True,exist_ok=True)
    from hashlib import sha1
    raw=subprocess.check_output(["git","-C",str(HERE),"cat-file","blob",SOURCE])
    assert sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()==SOURCE
    with tempfile.TemporaryDirectory() as td:
        directory=Path(td)
        cpp=directory/"atlas.cpp"
        exe=directory/"atlas"
        cpp.write_text(render(raw.decode()))
        subprocess.run(["g++","-std=c++20","-O3",str(cpp),"-o",str(exe)],check=True)
        for high in [13,33]:
            command=[str(exe),str(high),"10","50000000"]
            result=subprocess.run(command,check=True,capture_output=True,text=True)
            (outdir/f"scale-{high}.stdout").write_text(result.stdout)
            report=read_squares(result.stdout,high)
            (outdir/f"scale-{high}.json").write_text(json.dumps(report,indent=2)+"\n")
            if high==13:
                assert any(r["mask"]=="16f7" for r in report["squares"])
            print(high,report["summary"],flush=True)
            if report["partials"]:
                raise RuntimeError("unfinished cases recorded in the report")
if __name__=="__main__":
    main(Path(sys.argv[1]))
