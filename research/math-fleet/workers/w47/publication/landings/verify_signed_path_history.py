from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import Request, urlopen
import argparse, json, time

SITE="https://lefttosolve.com"
AGENT="math-work-public-verdict-read/1"
def get(path,query=None):
    url=SITE+path+("?" + urlencode(query) if query else "")
    for attempt in range(4):
        try:
            with urlopen(Request(url,headers={"Accept":"application/json","User-Agent":AGENT}),timeout=25) as response:
                return json.load(response)
        except (HTTPError,URLError,TimeoutError,ConnectionError) as exc:
            if attempt==3 or isinstance(exc,HTTPError) and 400<=exc.code<500 and exc.code!=429: raise
            time.sleep(2**attempt)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--through",type=int)
    ap.add_argument("--head-hash")
    ap.add_argument("--handle",default="tharunekam")
    ap.add_argument("--targets",type=Path,required=True)
    ap.add_argument("--out",type=Path,required=True)
    args=ap.parse_args(); args.out.mkdir(parents=True,exist_ok=True)
    paths=set(json.loads(args.targets.read_text()))
    current=get("/api/receipts",{"after":0,"limit":1})["head"]
    end=args.through or current["seq"]; assert end<=current["seq"]
    expected=args.head_hash or current["hash"]; assert end==current["seq"] or args.head_hash
    cache=args.out/"pages";cache.mkdir(exist_ok=True)
    def page(after):
        count=min(1000,end-after)
        file=cache/f"{after}-{count}.json"
        if file.exists():return json.loads(file.read_bytes())
        chunk=get("/api/receipts",{"after":after,"limit":count})["receipts"]
        assert len(chunk)==count,(after,count,len(chunk))
        file.write_text(json.dumps(chunk,separators=(",",":")))
        return chunk
    previous="0"*64; seq=0;selected=[];own={}; allown=0
    with ThreadPoolExecutor(max_workers=4) as pool:
        for part in pool.map(page,range(0,end,1000)):
            for row in part:
                seq+=1
                f=row["line"].split(" ")
                assert len(f)==10 and f[0]=="r1" and int(f[1])==seq==row["seq"] and f[-1]==previous
                assert sha256(row["line"].encode()).hexdigest()==row["entryHash"]
                previous=row["entryHash"]
                if f[3]==args.handle:own[f[7]]=own.get(f[7],0)+1;allown+=1
                if f[4] in paths:selected.append(dict(seq=seq,at=f[2],handle=f[3],path=f[4],blob=f[5],sha256=f[6],submission=f[7],entry_hash=previous))
    assert seq==end and previous==expected
    receipt=dict(through=end,head_hash=previous,own_count=allown,own_submissions=own,targets=sorted(paths),matches=selected)
    (args.out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print("verified",end,previous,"own",allown,len(own),"target matches",len(selected),flush=True)
if __name__=="__main__":main()
