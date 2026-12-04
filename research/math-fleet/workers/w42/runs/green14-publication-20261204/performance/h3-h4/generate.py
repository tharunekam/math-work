"""Replace two byte-identified ranges of the launched H3 or H4 source with the audited H2 lookups."""
import argparse
import hashlib
import json
from pathlib import Path
import re

sha=lambda data: hashlib.sha256(data).hexdigest()
def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

BASELINE = {
    3: "d022a0aa41dbbddf5c57dd809cdf623aaac877d50ec1e8d6ae614e1591609f30",
    4: "1b73f2f396569430c5f41a375b9e251b7af035531b1819d0c35b0a99d3131165",
}
OLD_PREFIX = "8da85febae28045e8e151a85be2cd5c19723c3c82a2209a787b3abf083135069"
NEW_PREFIX = "ad82e50dba30b793caee291ba8c2edff9716f784fd23720f75abdcf5ff94472c"
SELECTOR = b"""private def selectRows (s : State) : Nat :=
  let counts := s.candidates * kernel
  let b0 := counts
  let b1 := counts >>> 1
  let b2 := counts >>> 2
  let b3 := counts >>> 3
  let live := rails ^^^ (rails &&& s.marked)
  let clear := fun (rows bits : Nat) => rows ^^^ (rows &&& bits)
  let preferZero := fun (rows bits : Nat) =>
    let z := clear rows bits
    bif Nat.beq z 0 then rows else z
  let highPair := b3 ||| b2
  let firstPair := clear live (highPair ||| b1)
  bif Nat.beq firstPair 0 then
    let firstFour := clear live highPair
    bif Nat.beq firstFour 0 then
      let firstEight := clear live b3
      bif Nat.beq firstEight 0 then
        preferZero (preferZero (preferZero live b2) b1) b0
      else
        preferZero (preferZero firstEight b1) b0
    else
      preferZero firstFour b0
  else
    preferZero firstPair b0
"""

def decoder():
    points = {pow(16,p,443):p for p in range(218)}
    rows = {pow(16,(d-1)*218+a+14*d,6547):16*a+d for d in range(1,16) for a in range(218-14*d)}
    assert len(points)==218 and len(rows)==1590 and 0 not in points and 0 not in rows
    rows[0]=1
    pack=lambda fields,width:sum(v << (width*k) for k,v in fields.items())
    return f"""private def pointDecode : Nat := 0x{pack(points,8):x}

private def rowDecode : Nat := 0x{pack(rows,12):x}

private def firstBit (x : Nat) : Nat :=
  x ^^^ (x &&& (x-1))

private def readRow (m : Nat) : Nat × Nat :=
  let entry := (rowDecode >>> (12 * (firstBit m % 6547))) &&& 4095
  (entry >>> 4, entry &&& 15)

private def readPoint (m : Nat) : Nat :=
  (pointDecode >>> (8 * (firstBit m % 443))) &&& 255

""".encode()

def build(source,destination):
    data=source.read_bytes()
    target=int(source.stem.rsplit(".H",1)[1])
    assert target in BASELINE and sha(data)==BASELINE[target], "Source differs from the launched proof"
    begin=data.index(b"private def board : Nat")
    ds=data.index(b"private def decode : Nat",begin)
    de=data.index(b"private def bases : Array Nat",ds)
    ss=data.index(b"private def selectRows ",de)
    se=data.index(b"\n  live\n",ss)+len(b"\n  live\n")
    assert sha(data[begin:se])==OLD_PREFIX, "Shared original search code must equal H2 byte for byte"
    parts=(data[begin:ds],decoder(),data[de:ss],SELECTOR)
    prefix=b"".join(parts)
    assert sha(prefix)==NEW_PREFIX, "New shared search code must equal the audited H2 variant byte for byte"
    new=data[:begin]+prefix+data[se:]
    assert len(new)<=524288
    assert new[:begin]+data[begin:se]+new[begin+len(prefix):]==data
    suffix=data[se:]
    assert suffix==new[begin+len(prefix):]
    # Count declaration starts directly; record changed semantics in the report.
    oldnames=set(re.findall(rb'^private def (\w+)',data[begin:se],re.M))
    newnames=set(re.findall(rb'^private def (\w+)',prefix,re.M))
    assert oldnames-newnames=={b"decode",b"findIndex"} and newnames-oldnames=={b"pointDecode",b"rowDecode"}
    dest=destination/source.name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(new)
    note={"target":source.stem,"original_sha256":sha(data),"original_git_blob":blob(data),
          "bytes":len(new),"sha256":sha(new),"git_blob":blob(new),
          "old_common_prefix_sha256":OLD_PREFIX,"new_common_prefix_sha256":NEW_PREFIX,
          "unchanged_before_common_prefix_bytes":begin,"unchanged_before_common_prefix_sha256":sha(data[:begin]),
          "unchanged_after_common_prefix_bytes":len(suffix),"unchanged_after_common_prefix_sha256":sha(suffix),
          "unchanged_splitHint_declarations":len(re.findall(rb"^private def splitHint ",suffix,re.M)),
          "unchanged_certificate_constant_declarations":len(re.findall(rb"^private def packet\d+ ",suffix,re.M)),
          "unchanged_endpoint_declarations":len(re.findall(rb"^def endpointCase ",suffix,re.M)),
          "removed_private_declarations":["decode","findIndex"],"added_private_declarations":["pointDecode","rowDecode"],
          "replaced_private_declaration_bodies":["readRow","readPoint","selectRows"],
          "unchanged_firstBit":True}
    print(json.dumps(note,indent=2))

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument("source",type=Path);cli.add_argument("outdir",type=Path)
    a=cli.parse_args();build(a.source,a.outdir)
