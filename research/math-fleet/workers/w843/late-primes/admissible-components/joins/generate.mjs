import {readFileSync, writeFileSync, mkdirSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";

function joins(original, row) {
  const gap=row.gap, prefix="Case"+gap, ns="Fleet687.Component."+prefix;
  const info=row.files.find(f=>f.name===prefix+".lean");
  const sha=s=>createHash("sha256").update(s).digest("hex");
  if(sha(original)!==info.sha256)throw Error("final original source differs");
  const files={}, entries=[], dependencies=new Map();
  for (const part of row.parts) for (const node of part.frontier_nodes) {
    if(dependencies.has(node))throw Error("repeated frontier id");
    dependencies.set(node,part.module);
  }
  function emit(name, imports, body, theorems) {
    if(new Set(theorems).size!==theorems.length||name in files)throw Error("repeated output");
    const header=[...new Set(imports)].sort().map(m=>"import "+m).join("\n")+
      "\n\nnamespace "+ns+"\nopen Fleet687.Component\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n";
    files[name+".lean"]=header+body.trimEnd()+"\n\n"+theorems.map(d=>"#print axioms "+d).join("\n")+"\nend "+ns+"\n";
    entries.push({module:name,imports:[...new Set(imports)].sort(),declarations:theorems.map(d=>ns+"."+d),sha256:sha(files[name+".lean"])});
  }
  const start=original.indexOf("private theorem bounded"), norm=original.indexOf("theorem upper_in_normalized_period"),
     lower=original.indexOf("private def tail : List Nat := "), upper=original.indexOf("theorem upper {x : Nat}"), end=original.indexOf("#print axioms upper");
  if(!(start>=0&&start<norm&&norm<lower&&lower<upper&&upper<end))throw Error("unrecognized original source");
  const blocks=original.slice(start,norm).trimEnd().split(/\n\n(?=private theorem bounded)/);
  if(blocks.length!==row.internal_nodes)throw Error("missing internal proof");
  for(const block of blocks) {
    const d=/^private theorem bounded(\d+) :/.exec(block);
    if(!d)throw Error("unrecognized internal proof");
    const id=Number(d[1]), node=row.nodes[id];
    if(node.id!==id||!node.children||node.frontier||dependencies.has(id))throw Error("unexpected internal id");
    const refs=Array.from(block.matchAll(/\bbounded(\d+)\b/g),m=>Number(m[1]));
    if(JSON.stringify(refs)!==JSON.stringify([id,...node.children])||node.children.some(c=>!dependencies.has(c)))throw Error("child proof mismatch");
    const m=prefix+"Join"+String(id).padStart(3,"0");
    emit(m,node.children.map(c=>dependencies.get(c)),block.slice("private ".length),["bounded"+id]);
    dependencies.set(id,m);
  }
  if(dependencies.size!==row.nodes.length)throw Error("incomplete dependency graph");
  emit(prefix+"Normalized",[dependencies.get(0)],original.slice(norm,lower),["upper_in_normalized_period"]);
  emit(prefix+"Attainable",[prefix+"Data"],original.slice(lower,upper),["attainable"]);
  emit(prefix,[prefix+"Normalized",prefix+"Attainable"],original.slice(upper,end),["upper"]);
  return {files,entries};
}

const [directory, number, output]=process.argv.slice(2);
const gap=Number(number);
if(![9,10].includes(gap)||!output)throw Error("expected input, gap 9 or 10 and output");
const row=JSON.parse(readFileSync(join(directory,"manifest.json"))).cases.find(c=>c.gap===gap);
const original=readFileSync(join(directory,"case"+gap,"Case"+gap+".lean"),"utf8");
const {files,entries}=joins(original,row);
mkdirSync(output,{recursive:true});
for(const [name,source]of Object.entries(files))writeFileSync(join(output,name),source);
writeFileSync(join(output,"modules.json"),JSON.stringify(entries,null,2)+"\n");
