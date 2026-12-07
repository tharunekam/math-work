import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {join} from "node:path";

function recover(distance,plan,rootPath,markedSource,budgetSource){
 function grab(src,name,next){const a=src.indexOf("function "+name+"("),b=src.indexOf("\nfunction "+next+"(",a);if(a<0||b<a)throw Error("generator boundary "+name);return src.slice(a,b).trim();}
 const markedPattern=eval("("+grab(markedSource,"markedPattern","newReduction")+")");
 const graphTarget=eval("("+grab(budgetSource,"graphTarget","graphPremises")+")");
 const graphPremises=eval("("+grab(budgetSource,"graphPremises","caseReduction")+")");
 const caseReduction=eval("("+grab(budgetSource,"caseReduction","proveActiveIntervals")+")");
 const diagram=new Map(plan.patterns.map(x=>[x.id,x])),out={};
 function walk(node,path,current,absent,top){
  if("leaf" in node)return;
  const row=caseReduction(path,distance,plan.root,current,absent,node.diagram,diagram);
  out[row.path]=row.text;
  walk(node.present,row.children[0],node.diagram,absent,false);
  walk(node.absent,row.children[1],current,[...absent,node.diagram],false);
 }
 walk(plan.tree,rootPath,plan.root,[],true);
 return out;
}

const root=process.argv[2];
if (!root) throw Error("Supply the exact original W402 worker directory at 49f8e641ae639c2b5aded02d916164a156aebcc3");
const manifest=JSON.parse(readFileSync(new URL("provenance.json",import.meta.url),"utf8"));
const sources=Object.fromEntries(manifest.inputs.map(row=>{
  const raw=readFileSync(join(root,row.path));
  if(createHash("sha256").update(raw).digest("hex")!==row.sha256) throw Error("Original input differs "+row.path);
  return [row.path,raw.toString("utf8")];
}));
const plan=JSON.parse(sources["checker/compact-marked-partitions.json"])[5];
const out=recover(5,plan,plan.source,sources["search/marked_packet.mjs"],sources["search/marked_budget_packet.mjs"]);
for(const row of manifest.files){
  const raw=Buffer.from(out[row.path],"utf8");
  const expected=readFileSync(new URL(row.path,import.meta.url));
  const blob=createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex");
  if(!raw.equals(expected)||raw.length!==row.bytes||createHash("sha256").update(raw).digest("hex")!==row.sha256||blob!==row.blob) throw Error("Accepted source differs "+row.path);
  console.log(row.path,raw.length,row.sha256,blob);
}
