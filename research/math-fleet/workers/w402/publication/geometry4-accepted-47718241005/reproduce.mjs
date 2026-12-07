import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {join} from "node:path";

function recover(distance,plan,rootPath,markedSource,budgetSource,builder){
 function grab(src,name,next){const a=src.indexOf("function "+name+"("),b=src.indexOf("\nfunction "+next+"(",a);if(a<0||b<a)throw Error("generator boundary "+name);return src.slice(a,b).trim();}
 const markedPattern=eval("("+grab(markedSource,"markedPattern","newReduction")+")");
 const graphTarget=eval("("+grab(budgetSource,"graphTarget","graphPremises")+")");
 const graphPremises=eval("("+grab(budgetSource,"graphPremises","caseReduction")+")");
 const caseReduction=eval("("+grab(budgetSource,"caseReduction","proveActiveIntervals")+")");
 const start=builder.indexOf("  const strong="),end=builder.indexOf("  const diagrams=",start);
 if(start<0||end<start)throw Error("direct source premises absent");
 const strong=eval("(()=>{"+builder.slice(start,end)+"return strong;})()");
 const diagram=new Map(plan.patterns.map(x=>[x.id,x])),out={};
 function walk(node,path,current,absent,top){
  if("leaf" in node)return;
  const row=caseReduction(path,distance,plan.root,current,absent,node.diagram,diagram,strong);
  if(!top)out[row.path]=row.text.replaceAll("near independent smaller","near independent").replaceAll("Erdos64ShortCycles","Erdos64Near"+distance).replaceAll("W402Short","Erdos64NearSearch"+distance);
  walk(node.present,row.children[0],node.diagram,absent,false);
  walk(node.absent,row.children[1],current,[...absent,node.diagram],false);
 }
 walk(plan.tree,rootPath,plan.root,[],true);
 return out;
}

const root=process.argv[2];
if (!root) throw Error("Supply the exact original W402 worker directory at d41298578a0bd2f9cc13b65d7e0bf1b87a9d0e72");
const manifest=JSON.parse(readFileSync(new URL("provenance.json",import.meta.url),"utf8"));
const sources=Object.fromEntries(manifest.inputs.map(row=>{
  const raw=readFileSync(join(root,row.path));
  if(createHash("sha256").update(raw).digest("hex")!==row.sha256) throw Error("Original input differs "+row.path);
  return [row.path,raw.toString("utf8")];
}));
const plan=JSON.parse(sources["checker/compact-marked-partitions.json"])[4];
const out=recover(4,plan,plan.source,sources["search/marked_packet.mjs"],sources["search/marked_budget_packet.mjs"],sources["search/build_compact_near_parts.mjs"]);
for(const row of manifest.files){
  const raw=Buffer.from(out[row.path],"utf8");
  const expected=readFileSync(new URL(row.path,import.meta.url));
  const blob=createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex");
  if(!raw.equals(expected)||raw.length!==row.bytes||createHash("sha256").update(raw).digest("hex")!==row.sha256||blob!==row.blob) throw Error("Accepted source differs "+row.path);
  console.log(row.path,raw.length,row.sha256,blob);
}
