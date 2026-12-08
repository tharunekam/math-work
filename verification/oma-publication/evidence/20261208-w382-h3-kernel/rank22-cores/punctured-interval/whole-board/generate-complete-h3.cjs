"use strict";

/** Generate the independent H3 proof from fully decoded physical AP witnesses.
 * Data words are positive Lean numerals, with a high sentinel byte. The
 * certificate decoder requires that sentinel to remain after the last node.
 */
function buildH3(original,physical,catalogue,archive,codec) {
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  function packedNat(raw) {
    const bytes=[];
    for(let i=0;i<raw.length;i+=4) {
      const a=alphabet.indexOf(raw[i]),b=alphabet.indexOf(raw[i+1]);
      const c=alphabet.indexOf(raw[i+2]),d=alphabet.indexOf(raw[i+3]);
      bytes.push((a<<2)|(b>>>4));if(c>=0)bytes.push(((b&15)<<4)|(c>>>2));if(d>=0)bytes.push(((c&3)<<6)|d);
    }
    let number=1n;for(let i=bytes.length-1;i>=0;i--)number=(number<<8n)+BigInt(bytes[i]);
    return number.toString();
  }
  const depth=t=>t[0]===2?1+Math.max(...t[3].map(depth)):1;
  const rows=archive.slice().sort((x,y)=>x[0]-y[0]);
  if(rows.length!==2892||new Set(rows.map(r=>r[0])).size!==2892)throw Error("incomplete unique rank-23 catalogue");
  const definitions=[],buckets=[];let highest=0,bytes=0;
  for(let i=0;i<rows.length;i+=8){
    const slice=rows.slice(i,i+8),name="wordBucket"+i;
    const entries=slice.map(([word,payload])=>{
      const tree=codec.decodeTree(payload),height=depth(tree),number=packedNat(payload);
      highest=Math.max(highest,height);bytes+=number.length;
      return "    ⟨"+word+", "+height+", "+number+"⟩";
    });
    definitions.push("set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\nprivate def "+name+" : Dictionary :=\n  bucket [\n"+entries.join(",\n")+"\n  ] (by decide +kernel)\n");
    buckets.push({name,min:slice[0][0]});
  }
  let level=0,items=buckets;
  while(items.length>1){
    const next=[];
    for(let i=0;i<items.length;i+=2){
      if(i+1===items.length){next.push(items[i]);continue;}
      const l=items[i],r=items[i+1],name="branchLevel"+level+"Pair"+i;
      definitions.push("private def "+name+" : Dictionary := fork "+r.min+" "+l.name+" "+r.name+"\n");
      next.push({name,min:l.min});
    }
    items=next;level++;
  }
  definitions.push("def completeCatalogue : Dictionary := "+items[0].name+"\n\nend OMA.Erdos142.Omission\n");
  const closeLeft="end Erdos142Interval90.LeftTwentyThree";
  const cut=original.indexOf(closeLeft)+closeLeft.length;
  if(cut<closeLeft.length)throw Error("registered left enumerator absent");
  const kernel=physical.slice(physical.indexOf("namespace OMA.Erdos142.Omission")).split("\n").filter(l=>!l.startsWith("#print axioms ")).join("\n");
  const ranksStart=original.indexOf("namespace Erdos142Interval90.WholeRight23");
  const afterRanks=original.indexOf("end Erdos142Interval90.WholeRight23",ranksStart)+"end Erdos142Interval90.WholeRight23".length;
  const ranks=original.slice(ranksStart,afterRanks).replace(
     "def rightOK := ImplicitSeventeen.good ShortCapacity.cap",
     "def rightOK := _root_.OMA.Erdos142.Omission.completeCatalogue.has");
  if(!ranks.includes("completeCatalogue.has"))throw Error("left Boolean predicate not replaced");
  const finish=original.indexOf("namespace FourTermInterval\ndef backwards",afterRanks);
  if(finish<0)throw Error("registered conclusion adapter absent");
  const conclusion="namespace FourTermInterval\n"+
    "theorem opposite23 {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23) : count s 45 45 ≤ 17 := by\n"+
    "  apply Erdos142Interval90.LeftTwentyThree.covers free left Erdos142Interval90.WholeRight23.rightOK\n"+
    "  · intro word held accepted\n"+
    "    have bound := _root_.OMA.Erdos142.Omission.completeCatalogue.sound word accepted s free\n"+
    "      (fun j hj => (held j (List.mem_filter.mp hj).2).2)\n"+
    "    exact bound\n"+
    "  · exact Erdos142Interval90.WholeRight23.all_ranks\nend FourTermInterval\n";
  let header=original.slice(0,cut);
  const begin=header.indexOf("/-!"),end=header.indexOf("-/",begin);
  if(begin>=0&&end>=0)header=header.slice(0,begin)+"/-! The registered W382 left-half enumeration reduces the 23-point case to 2,892 physical AP-omission certificates. Each certificate is checked in the Lean kernel. -/"+header.slice(end+2);
  const source=header+"\nend OMA.Erdos142P23Suffix\n\n"+kernel+"\n"+catalogue+definitions.join("\n")+"\nnamespace OMA.Erdos142P23Suffix\n"+ranks+"\n\n"+conclusion+"\n"+original.slice(finish);
  return {source,report:{rank:23,opposite_bound:17,unique_left_words:rows.length,buckets:buckets.length,depth_of_lookup:level,largest_proof_fuel:highest,digits_of_all_packed_numerals:bytes,source_characters:source.length}};
}
module.exports={buildH3};
if(require.main===module) {
  const fs=require("node:fs"),path=require("node:path");
  const [original,physical,catalogue,archiveDir,output]=process.argv.slice(2);
  const receipt=JSON.parse(fs.readFileSync(path.join(archiveDir,"receipt.json"),"utf8"));
  let rows=[];for(let i=0;i<receipt.packed_pages;i++)rows.push(...fs.readFileSync(path.join(archiveDir,"page-"+i+".jsonl"),"utf8").trim().split("\n").map(JSON.parse));
  const result=buildH3(...[original,physical,catalogue].map(p=>fs.readFileSync(p,"utf8")),rows,require("../packed-tree.cjs"));
  fs.writeFileSync(output,result.source);console.log(JSON.stringify(result.report));
}