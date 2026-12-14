#!/usr/bin/env python3
"""Materialize the single approved GitHub artifact file reference."""
from pathlib import Path
import argparse,datetime,hashlib,json,os,sys,time,urllib.parse,urllib.request
def main():
    p=argparse.ArgumentParser();p.add_argument("--output",type=Path,required=True);p.add_argument("--receipt",type=Path,required=True)
    p.add_argument("--file-id",required=True);a=p.parse_args()
    url=sys.stdin.read().strip()
    receipt={"artifact_id":16734491792,"file_id":a.file_id,"expected_bytes":5900112,
        "expected_sha256":"dae226edcfac0a1f4115cc3bff7491e810a96afd763c9042a53c77326dab3abd",
        "download_host":urllib.parse.urlsplit(url).netloc,
        "started_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"success":False}
    t=time.monotonic();count=0;h=hashlib.sha256()
    try:
        assert not a.output.exists(),"archive destination exists"
        with urllib.request.urlopen(url,timeout=60) as response,a.output.open("xb") as out:
            receipt["http_status"]=response.status
            assert response.status==200
            while True:
                data=response.read(1024*1024)
                if not data:break
                count+=len(data);assert count<=5900112,"unexpected archive byte count"
                out.write(data);h.update(data)
            out.flush();os.fsync(out.fileno())
        receipt.update(actual_bytes=count,actual_sha256=h.hexdigest())
        assert count==receipt["expected_bytes"] and h.hexdigest()==receipt["expected_sha256"],"archive size/digest mismatch"
        receipt["success"]=True
    except BaseException as error:
        receipt["error"]=repr(error)
    finally:
        receipt["elapsed_seconds"]=time.monotonic()-t
        receipt["finished_utc"]=datetime.datetime.now(datetime.timezone.utc).isoformat()
        a.receipt.write_text(json.dumps(receipt,indent=2)+"\n")
        print(json.dumps(receipt),flush=True)
    return 0 if receipt["success"] else 1
if __name__=="__main__":raise SystemExit(main())
