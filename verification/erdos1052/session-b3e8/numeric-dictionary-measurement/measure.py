#!/usr/bin/env python3
"""Measure a pure-Nat fixed-token dictionary proposal. No Lean proof is claimed."""
from collections import Counter
import hashlib,heapq,json,time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
raw=(ROOT/"original-922.json").read_bytes();source=json.loads(raw)
rows=source["rows"];hexes=[r["certificate"][2:] for r in rows]
assert len(rows)==922 and len({(r["mode"],r["index"]) for r in rows})==922
start=time.monotonic()
counts=Counter(h[i:i+n] for h in hexes for n in range(2,9) for i in range(len(h)-n+1))
original_literal_bytes=sum(len(h)+2 for h in hexes)
report={"scope":"Static source-size measurement and Python integer round trips only; no Lean compilation, kernel identity or row proof",
 "session_id":source["session_id"],"input_sha256":hashlib.sha256(raw).hexdigest(),"rows":922,
 "ordinary_rows":sum(r["mode"]=="ordinary" for r in rows),"six_hole_rows":sum(r["mode"]=="sixHoles" for r in rows),
 "original_literal_bytes":original_literal_bytes,"distinct_patterns_2_through_8":len(counts),"entry_bits":35,
 "dictionary_entry_encoding":"3 low bits encode hex length minus1; next32bits encode the token value; entry i occupies bits[35i,35i+34]",
 "sentinel_encoding":"Start packed token word at1; shift left by k and append each k-bit token ID from left to right. Decode until the remaining word is exactly1.",
 "selection":"Frequency times per-use bit saving minus35entry bits; deterministic lexical tiebreak; minimum-token-count dynamic programming with longer-token tiebreak.",
 "variants":[]}
for size in [128,256,512]:
 k=(size-1).bit_length()
 selected=heapq.nsmallest(size-16,counts,key=lambda p:(-(counts[p]*(4*len(p)-k)-35),-len(p),p))
 dictionary=list("0123456789abcdef")+selected
 assert len(dictionary)==size and len(set(dictionary))==size
 index={s:i for i,s in enumerate(dictionary)}
 table=sum((((int(s,16)<<3)|(len(s)-1))<<(35*i)) for i,s in enumerate(dictionary))
 encodings=[];used=Counter();token_total=0
 for row,h in zip(rows,hexes):
  cost=[0]*(len(h)+1);choice=[None]*len(h)
  for p in range(len(h)-1,-1,-1):
   best=1+cost[p+1];token=h[p]
   for length in range(2,min(8,len(h)-p)+1):
    candidate=h[p:p+length]
    if candidate in index:
     value=1+cost[p+length]
     if value<best or (value==best and length>len(token)):best,token=value,candidate
   cost[p]=best;choice[p]=token
  tokens=[];p=0
  while p<len(h):tokens.append(choice[p]);p+=len(choice[p])
  assert "".join(tokens)==h
  word=1
  for token in tokens:word=(word<<k)|index[token];used[token]+=1
  code=word;result=0;shift=0;steps=0
  while code>1:
   entry=(table>>(35*(code&((1<<k)-1))))&((1<<35)-1)
   length=(entry&7)+1;value=entry>>3
   assert value<(1<<(4*length))
   result+=value<<shift;shift+=4*length;code>>=k;steps+=1
  assert code==1 and result==int(h,16) and steps==len(tokens)
  token_total+=len(tokens)
  encodings.append({"mode":row["mode"],"index":row["index"],"base":row["base"],"tokens":len(tokens),"encoded":"0x"+format(word,"x")})
 dictionary_literal="0x"+format(table,"x")
 literal_bytes=sum(len(r["encoded"]) for r in encodings)
 # Three-byte call prefix d7/d8/d9 plus a space, actually length3, is kept explicit.
 expression_prefix=f"d{k} "
 expression_bytes=literal_bytes+len(expression_prefix)*len(rows)
 # Draft decoder arithmetic only; its size is counted, but this source is NOT Lean-checked.
 decoder=(f"private def t{k} : Nat := {dictionary_literal}\n"
          f"private def d{k} (n : Nat) : Nat :=\n"
          f"  let go := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)\n"
          f"    (fun _ next w => if w ≤ 1 then 0 else\n"
          f"      let e := (t{k} >>> (35 * (w % {1<<k}))) % {1<<35}\n"
          f"      (next (w >>> {k}) <<< (4 * (e % 8 + 1))) + (e >>> 3))\n"
          f"  go (n.log2 / {k} + 1) n\n")
 added_definition_bytes=len(decoder.encode())
 total=expression_bytes+added_definition_bytes
 bundle={"dictionary":dictionary,"dictionary_nat":dictionary_literal,"token_bits":k,"entry_bits":35,"encoded_rows":encodings,"draft_decoder_source_not_compiled":decoder}
 bundle_bytes=(json.dumps(bundle,separators=(",",":"))+"\n").encode()
 (ROOT/f"proposal-{size}.json").write_bytes(bundle_bytes)
 report["variants"].append({"dictionary_size":size,"pattern_entries":size-16,"raw_hex_fallback_entries":16,"token_bits":k,
 "round_trip_equalities_checked":len(rows),"tokens":token_total,"used_entries":len(used),"unused_entries":size-len(used),
 "max_row_tokens":max(r["tokens"] for r in encodings),"encoded_nat_literal_bytes":literal_bytes,
 "call_prefix_bytes":len(expression_prefix)*len(rows),"dictionary_nat_literal_bytes":len(dictionary_literal),
 "dictionary_and_draft_decoder_bytes":added_definition_bytes,"total_replacement_bytes":total,
 "net_bytes_saved_vs_original_literals":original_literal_bytes-total,
 "net_extra_saved_vs_existing_11298_suffix_saving":original_literal_bytes-total-11298,
 "proposal_sha256":hashlib.sha256(bundle_bytes).hexdigest(),"proposal_bytes":len(bundle_bytes)})
report["elapsed_seconds"]=time.monotonic()-start
report["proof_obligations_remaining"]="Decoder elaboration, every scalar Nat equality, exact table congruences and independent kernel/type/axiom replay remain entirely unverified. This is not an optimal dictionary search or a performance prediction."
(ROOT/"measurement.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
