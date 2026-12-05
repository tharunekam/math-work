"""Verify the union of successful census shards and compute the remaining-layer extrema."""
import argparse
import hashlib
import json
from pathlib import Path
from scan import INDEPENDENT_BLOB, WIDE_BLOB, witness

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("directory",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    records=[]
    for path in args.directory.rglob("receipt.json"):
        data=path.read_bytes()
        records.append((json.loads(data),hashlib.sha256(data).hexdigest()))
    records.sort(key=lambda e:e[0]["inclusive_indices"][0])
    if len(records)!=12:
        raise ValueError("Expected twelve independent receipts")
    cursor=150000000001
    hits=[]
    receipts=[]
    used=0
    for row, digest in records:
        lo,hi=row["inclusive_indices"]
        count=hi-lo+1
        if lo!=cursor or count<=0 or count>=30000000000:
            raise ValueError("Gap, overlap, oversized shard, or invalid order")
        if (row["tested_indices"]!=count or row["independent_fresh_indices"]!=count
            or row["wide_fresh_indices"]+row["wide_reused_indices"]!=count):
            raise ValueError("Inconsistent coverage accounting")
        pieces=sorted(row["wide_fresh_intervals"]+row["wide_reused_intervals"])
        next_index=lo
        for a,b in pieces:
            if a!=next_index or b<a:
                raise ValueError("Invalid component partition")
            next_index=b+1
        if next_index!=hi+1 or row["w109_source_git_blobs"]!=[WIDE_BLOB,INDEPENDENT_BLOB]:
            raise ValueError("Source binding or partition end mismatch")
        if row["wide_archive_sha256"]!="235008a21c6ee6f83d9f686aefaae7f16e1d813824adb48879e3dce0849ac003":
            raise ValueError("Wrong archive")
        for item in row["independently_verified_hits"]:
            if not lo<=item[0]<=hi or tuple(item)!=witness(item[0]):
                raise ValueError("Incorrect final witness")
            hits.append(item)
        used+=row["wide_reused_indices"]
        receipts.append({"inclusive_indices":[lo,hi],"receipt_sha256":digest})
        cursor=hi+1
    if cursor!=447213595500 or used!=6250000008:
        raise ValueError("Unexpected last index or archived intersection size")
    if [row[0] for row in hits]!=sorted({row[0] for row in hits}):
        raise ValueError("Repeated or unsorted final witness")
    if not {333098297181,333395920254}.issubset({row[0] for row in hits}):
        raise ValueError("Known high positive controls missing")
    result={"inclusive_indices":[150000000001,cursor-1],"tested_indices":297213595499,
            "wide_previously_scanned":used,"wide_new":297213595499-used,
            "count":len(hits),"minimum_member":hits[0][1],"maximum_member":hits[-1][1],
            "columns":["input_index","input_triangle","output_index","difference"],
            "hits":hits,"receipts":receipts}
    encoded=json.dumps(result,indent=2)+"\n"
    args.output.write_text(encoded)
    print(encoded,end="")

if __name__=="__main__":
    main()
