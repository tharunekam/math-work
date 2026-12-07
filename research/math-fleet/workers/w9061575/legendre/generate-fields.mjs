import {readFileSync} from "node:fs";

function renderFields(source, records) {
  const byRoot=new Map(records.map(r=>[r.x,r]));
  const marker=source.indexOf("/-- The 86 positive indices"),tail=source.slice(marker);
  const parts=source.slice(0,marker).split(/(?=^private abbrev p\d+ := Packet )/m);
  const header=parts.shift().replace("import FoldRank","import FoldFields")
    .replace("ShortPi FoldRank","ShortPi FoldRank").replace(/^open OMA.*$/m,l=>l.replace(" FoldRank","")+"\nopen FoldRank (Packet ranked)\nopen FoldFields (tested extend)");
  const out=[header.trimEnd(),""],tables=[];
  const options=["set_option maxRecDepth 32768 in","set_option maxHeartbeats 0 in"];
  for(const part of parts) {
    const pred=/^private abbrev (p\d+) := Packet (\d+)/.exec(part);
    const rank=/private theorem (ranked_\d+) :[^\n]*\n  ranked ([^\n]*)/.exec(part);
    const x=Number(pred[2]),field="v"+pred[1].slice(1),row=byRoot.get(x);
    let packed=0n;
    for(const [j,v] of row.cells) {
      if(v<0||v>=2**21)throw Error("saved child does not fit 21 bits");
      packed|=BigInt(v)<<BigInt(21*j);
    }
    out.push("private def "+field+" (j : ℕ) : ℕ := (0x"+packed.toString(16)+" >>> (21*j))%2097152",
      pred[0],"");
    const members=[...part.matchAll(/^private theorem (h\d+_\d+) : (p\d+) (\d+) (\d+) (\d+) := tested/gm)];
    let start=0,total=0,prev=null;
    for(const m of members) {
      const [lo,n,v]=m.slice(3).map(Number);
      if(lo!==start)throw Error("disconnected packet");
      total+=v;start+=n;
      const proof=prev?"extend "+field+" "+n+" "+v+" "+prev:"tested "+field;
      out.push(...options,"private theorem "+m[1]+" : "+pred[1]+" 0 "+start+" "+total+" := "+proof+" (by decide +kernel)","");
      prev=m[1];
    }
    if(!prev)throw Error("empty root");
    out.push(...options,rank[0],"    "+prev+" (by decide +kernel)","");
    tables.push([x,row.cells.length]);
  }
  if(tables.length!==47 || tables.reduce((n,r)=>n+r[1],0)!==3163)throw Error("missing fields");
  out.push(tail);return out.join("\n");
}

const read=p=>readFileSync(new URL(p,import.meta.url),"utf8");
process.stdout.write(renderFields(read("SolutionFold.lean"),JSON.parse(read("../verification/fixed-child-counts.json"))));
