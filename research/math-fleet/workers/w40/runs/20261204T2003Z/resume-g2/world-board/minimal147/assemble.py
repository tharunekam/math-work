"""Restrict the actual prefix-coded transition sequence by a checked geometric conflict certificate."""
import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re

SOURCE = "c242bbbc4254b85e591c7d1d316b39109284c13874bd11f4ffd99f70abe29cfb"
ORIGINAL_ORDER = "07a5b0db676e5a7bde4045add39562ae61f46b356ebee37f00ecfd1a4f35432d"
# (Low bits, number of low bits, payload width), read from the original W40RiceTape.header.
CODES = [(0,3,1),(1,3,5),(2,3,3),(3,3,7),(4,3,2),(5,3,6),(6,3,4),
         (7,4,0),(15,5,8),(31,6,9),(63,7,14),(127,8,10),(255,9,12),(511,10,11),(1023,10,13)]


def tape_digest(ranks):
    return sha256((" ".join(map(str,ranks))+"\n").encode()).hexdigest()


def decode(n,word):
    out=[]
    previous=0
    for _ in range(n):
        prefix,length,width=next(v for v in CODES if word%2**v[1]==v[0])
        word >>= length
        payload=word%2**width
        word >>= width
        value=payload if width==14 else previous+(1<<width)-1+payload
        if not 0<=value<8779:
            raise ValueError("Decoded geometric rank outside the physical row table")
        out.append(value)
        previous=value+1
    if word:
        raise ValueError("Unused rank bits")
    return out


def encode(ranks):
    result=0
    pos=0
    previous=0
    for v in ranks:
        width=14 if v<previous else (v-previous+1).bit_length()-1
        bits,length,_=next(row for row in CODES if row[2]==width)
        payload=v if width==14 else v-previous+1-(1<<width)
        result |= bits<<pos
        pos+=length
        result |= payload<<pos
        pos+=width
        previous=v+1
    if decode(len(ranks),result)!=ranks:
        raise ValueError("Rank sequence did not round-trip")
    return result


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for name in ["physical","mask","certificate","output"]:
        ap.add_argument(name,type=Path)
    args=ap.parse_args()
    raw=args.physical.read_bytes()
    if sha256(raw).hexdigest()!=SOURCE:
        raise ValueError("Wrong physical propagation source")
    src=raw.decode()
    meta=json.loads(args.certificate.read_bytes())
    packed=args.mask.read_bytes()
    if sha256(packed).hexdigest()!=meta["keep_bits_xz_sha256"] or meta["initial_visits"]!=52664:
        raise ValueError("Wrong independently verified occurrence mask")
    raw_mask=lzma.decompress(packed)
    if len(raw_mask)!=6583:
        raise ValueError("Wrong bitmask width")
    bits=int.from_bytes(raw_mask,"little")
    if len(raw)!=390009 or meta["raw_sha256"]!="915f89002b82437435cccf451de81d9bfe757b16896cc72b395b7102903d0645":
        raise ValueError("Wrong specialized candidate or deletion-minimal rank commitment")
    if meta["keep_bits_xz_sha256"]!="03696d90c4e45d8b1c8562c51f487c67d9d749ab003557478a459ccfd0f7ed8e":
        raise ValueError("Wrong compressed selection")
    begin=src.index("private def chunk0",src.index("namespace W40RiceTape\n"))
    finish=src.index("\n",src.index("def pages :",begin))+1
    original=[rank for m in re.finditer(r"\((\d+),(0x[0-9a-f]+)\)",src[begin:finish]) for rank in decode(int(m[1]),int(m[2],16))]
    if len(original)!=52664 or tape_digest(original)!=ORIGINAL_ORDER or bits.bit_count()!=35161:
        raise ValueError("Mismatch in original physical occurrence order or retained count")
    kept=[rank for j,rank in enumerate(original) if bits&(1<<j)]
    if tape_digest(kept)!=meta["raw_sha256"]:
        raise ValueError("Physical filtered ranks do not match the independent deletion audit")
    pieces=[kept[i:i+240] for i in range(0,len(kept),240)]
    if len(pieces)!=147 or [len(p) for p in pieces]!=[240]*146+[121]:
        raise ValueError("Incorrect physical piece counts")
    encoded=[f"({len(p)},{hex(encode(p))})" for p in pieces]
    groups=[encoded[i:i+16] for i in range(0,len(encoded),16)]
    table="".join(f"private def chunk{i} : Array (Nat × Nat) := #["+",".join(values)+"]\n" for i,values in enumerate(groups))
    table+="def pages : Array (Array (Nat × Nat)) := #["+",".join("chunk"+str(i) for i in range(len(groups)))+"]\n"
    new=src[:begin]+table+src[finish:]
    opts="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\n"
    drop=new.index(opts+"def b148 :=")
    restart=new.index("end W40WaveTape",drop)
    assert len(re.findall(r"def b\d+ := advance ",new[drop:restart]))==73
    new=new[:drop]+new[restart:]
    assert new.count("W40WaveTape.b220")==2
    new=new.replace("W40WaveTape.b220","W40WaveTape.b147")
    assert re.findall(r"def b(\d+) := advance ",new)==list(map(str,range(1,148)))
    assert src[:begin]==new[:begin] and src.split("def piece (i : Nat) :=",1)[1].split(opts+"def b148",1)[0]==new.split("def piece (i : Nat) :=",1)[1].split("end W40WaveTape\n\nnamespace W40Joint\nopen W40PackedBoard W40SharedWorlds W40SharedGeometry W40Coloring",1)[0]
    result=new.encode()
    if len(result)>524288:
        raise ValueError("Upstream source size exceeded")
    dst=args.output
    dst.parent.mkdir(parents=True,exist_ok=True)
    dst.write_bytes(result)
    compressed=lzma.compress(result,preset=6)
    dst.with_suffix(".lean.xz").write_bytes(compressed)
    report={"original_source":SOURCE,"original_rank_text_sha256":ORIGINAL_ORDER,"rank_text_sha256":tape_digest(kept),
            "selection_sha256":meta["keep_bits_xz_sha256"],"selection_artifact":meta["artifact"],
            "source_bytes":len(result),"source_sha256":sha256(result).hexdigest(),"compressed_bytes":len(compressed),
            "compressed_sha256":sha256(compressed).hexdigest(),"stages":len(pieces),"visits":len(kept),"worlds":17329}
    Path("expected-ranks.json").write_text(json.dumps(pieces,separators=(",",":"))+"\n")
    import base64, hashlib
    print("W40_MINIMAL_BITS="+base64.b64encode(raw_mask).decode(),flush=True)
    report["source_git_blob"]=hashlib.sha1(("blob "+str(len(result))+"\0").encode()+result).hexdigest()
    report["packed_piece_count"]=len(pieces)
    report["last_piece_count"]=len(pieces[-1])
    dst.with_suffix(".json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report),flush=True)


if __name__=="__main__":
    main()
