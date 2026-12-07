import {readFileSync} from "node:fs";
import * as machine from "../verification/fixed-machine-reference.mjs";

function foldSource(source){
  let removed=0, ranks=0, predicates=0;
  const stripped=source.replace("import RankPacket","import FoldRank")
    .replace("ShortPi RankPacket","ShortPi FoldRank")
    .replace(/^private def d(\d+) \(j : ℕ\) : ℕ :=\n  \(0x[0-9a-f]+ >>> \(39\*j\)\) % 549755813888\n/gm,()=>{removed++;return "";})
    .replace(/(private abbrev p\d+ := )Packet inclusive d(\d+) (\d+)/g,(_,p,d,x)=>{
      if(d!==x)throw Error("data and root mismatch");predicates++;return p+"Packet "+x;
    })
    .replace(/(^  ranked )d(\d+) (\d+) (\d+) /gm,(_,p,d,a,x)=>{
      if(d!==x)throw Error("rank and root mismatch");ranks++;return p+a+" "+x+" ";
    });
  if(removed!==47 || ranks!==47 || predicates!==47 || stripped.includes("39*j"))
    throw Error("incomplete stack removal");
  return stripped;
}


function rescheduleFold(source, api, width, budget, strict) {
  const marker=source.indexOf("/-- The 86 positive indices");
  const tail=source.slice(marker), parts=source.slice(0,marker).split(/(?=^private abbrev p\d+ := Packet )/m);
  let head=parts.shift();
  if(strict)head=head.replace("import FoldRank","import FoldStrict").replace(/^open OMA.*$/m, line=>line.replace(" FoldRank","")+"\nopen FoldRank (Packet ranked combine)\nopen FoldStrict (tested)");
  const output=[head.trimEnd(),""], intervals=[];
  const options=["set_option maxRecDepth 32768 in","set_option maxHeartbeats 0 in"];
  function value(depth,j,x) {
    const t=api.terminalValue(x,j);
    if(t!==undefined)return [t,1];
    if(depth===0)throw Error("unexpected fourth arithmetic layer");
    let sum=0,leaves=0;
    for(let k=0;k<j;k++) {
      const [v,w]=value(depth-1,k,Math.floor(x/api.cutoff(k+1)));
      sum+=v;leaves+=w;
    }
    return [api.terminalValue(x,0)-sum,leaves];
  }
  for(const part of parts) {
    const pred=/^private abbrev (p\d+) := Packet (\d+)/.exec(part);
    const rank=/^private theorem (ranked_\d+) : prime (\d+) = (\d+) :=\n  ranked (\d+) (\d+) (\d+) (\d+) (.*)$/m.exec(part);
    if(!pred||!rank||pred[2]!==rank[3]||rank[2]!==rank[6]||rank[3]!==rank[5])throw Error("unrecognized rank declaration");
    const jId=pred[1].slice(1),x=Number(pred[2]),a=Number(rank[4]),rootTotal=Number(rank[7]);
    output.push(pred[0],"");const names=[],sub=[];
    let s=0,loss=0,work=0,total=0;
    function flush(e) {
      const name="h"+jId+"_"+names.length;
      output.push(...options,"private theorem "+name+" : "+pred[1]+" "+s+" "+(e-s)+" "+loss+" := "+"tested"+" (by decide +kernel)","");
      names.push(name);sub.push([s,e-s,loss,work]);s=e;loss=0;work=0;
    }
    for(let j=0;j<a;j++) {
      const [v,w]=value(3,j,Math.floor(x/api.cutoff(j+1)));
      if(w>budget)throw Error("one child costs "+w+" terminal values");
      if(j>s && (j-s>=width||work+w>budget))flush(j);
      loss+=v;work+=w;total+=v;
    }
    if(s<a)flush(a);
    if(total!==rootTotal)throw Error("rank loss mismatch");
    const join=ns=>{if(ns.length===1)return ns[0];const m=ns.length>>1;return "(combine "+join(ns.slice(0,m))+" "+join(ns.slice(m))+")";};
    output.push(...options,rank[0],"    "+join(names)+" (by decide +kernel)","");
    intervals.push({x,sub});
  }
  output.push(tail);
  return {source:output.join("\n"),intervals};
}
const args=process.argv.slice(2);
let norm=false,strict=false,width=128,budget=null;
for(let i=0;i<args.length;i++){
  const s=args[i];
  if(s==="--norm-num")norm=true;
  else if(s==="--strict")strict=true;
  else if(s==="--width"||s==="--leaves"){
    const n=Number(args[++i]);
    if(!Number.isSafeInteger(n)||n<=0)throw Error("positive integer needed for "+s);
    if(s==="--width")width=n;else budget=n;
  }else throw Error("usage: node generate-fold.mjs [--norm-num] [--strict] [--width N] [--leaves N]");
}
const name=norm?"SolutionPacket":"SolutionPacketGcd";
let source=foldSource(readFileSync(new URL("./"+name+".lean",import.meta.url),"utf8"));
if(budget!==null)source=rescheduleFold(source,machine,width,budget,strict).source;
else if(strict)source=source.replace("import FoldRank","import FoldStrict").replaceAll(":= tested (by",":= FoldStrict.tested (by");
process.stdout.write(source);
