import {readFileSync} from "node:fs";
function serialSource(source) {
  const marker=source.indexOf("/-- The 86 positive indices");
  const tail=source.slice(marker),parts=source.slice(0,marker).split(/(?=^private abbrev p\d+ := Packet )/m);
  const head=parts.shift().replace("import FoldStrict","import FoldSerial")
    .replace("open FoldStrict (tested)","open FoldStrict (tested)\nopen FoldSerial (extend)");
  const out=[head.trimEnd(),""],sets=[];
  const options=["set_option maxRecDepth 32768 in","set_option maxHeartbeats 0 in"];
  for(const part of parts){
    const pred=/^private abbrev (p\d+) := Packet (\d+)/.exec(part);
    const ranked=/private theorem (ranked_\d+) :[^\n]*\n  ranked ([^\n]*)/.exec(part);
    if(!pred||!ranked)throw Error("missing rank prefix");
    out.push(pred[0],"");
    const rows=[...part.matchAll(/^private theorem (h\d+_\d+) : (p\d+) (\d+) (\d+) (\d+) := tested \(by decide \+kernel\)$/gm)];
    let start=0,total=0,prev=null;
    for(const row of rows) {
      const [s,n,v]=row.slice(3).map(Number);
      if(row[2]!==pred[1]||s!==start)throw Error("nonconsecutive scalar intervals");
      total+=v;start+=n;
      const proof=prev?"extend "+n+" "+v+" "+prev:"tested";
      out.push(...options,"private theorem "+row[1]+" : "+pred[1]+" 0 "+start+" "+total+" := "+proof+" (by decide +kernel)","");
      prev=row[1];
    }
    if(!prev)throw Error("empty rank proof");
    out.push(...options,ranked[0],"    "+prev+" (by decide +kernel)","");
    sets.push({x:Number(pred[2]),start,total,packets:rows.length});
  }
  out.push(tail);
  return {source:out.join("\n"),sets};
}
const args=process.argv.slice(2);
if(args.length>1||args.length===1&&args[0]!=="--ordinary")throw Error("usage: node generate-serial.mjs [--ordinary]");
const source=readFileSync(new URL("./SolutionFoldBounded.lean",import.meta.url),"utf8");
let result=serialSource(source).source;
if(args[0]==="--ordinary")result=result.replace("import FoldSerial","import FoldNormal")
  .replace("open FoldRank (Packet ranked combine)\nopen FoldStrict (tested)\nopen FoldSerial (extend)",
    "open FoldRank (Packet ranked tested)\nopen FoldNormal (extend)");
process.stdout.write(result);
