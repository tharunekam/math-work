"""Check the entire early multiset by two independent degree-82 recurrences."""
from collections import Counter
from pathlib import Path
import json
import os
import subprocess
import tempfile

from replay import DONOR, compile_program


def stream(exe,work,name,extra):
    fifo=work/(name+".fifo");os.mkfifo(fifo)
    log=work/(name+".log")
    with log.open("wb") as summary:
        p=subprocess.Popen([exe,str(DONOR),"4","10000000","1","511","1","0","0",str(fifo),*extra],stdout=summary,stderr=subprocess.DEVNULL)
        with fifo.open("rb") as rows:
            for row in rows:yield row.rstrip(b"\n")
        assert p.wait()==0
    report=log.read_text().splitlines()
    assert len(report)==126 and all(line.split()[3]=="closed" for line in report)


if __name__=="__main__":
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
        work=Path(tmp)
        a=compile_program(work,"early",["-DW845_H=82"])
        b=compile_program(work,"log-derivative",["-DW845_H=82"])
        counts=Counter(stream(a,work,"product",["0","1","0"]))
        total=sum(counts.values());unique=len(counts)
        assert (total,unique)==(195439,177154)
        for row in stream(b,work,"log",[]):
            assert counts[row]>0
            counts[row]-=1
        assert all(n==0 for n in counts.values())
        print(json.dumps({"subsets":126,"prefix_entries":total,"distinct_prefixes":unique,
                          "complete_multiset_equality":True},sort_keys=True))
