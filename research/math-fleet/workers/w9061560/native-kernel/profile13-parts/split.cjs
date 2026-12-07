"use strict";
const fs = require("node:fs"), path = require("node:path"), crypto = require("node:crypto");
function splitProfile13(source) {
 const insist=(c,m)=>{if(!c)throw Error(m)};
 const common="OMA.W315FirstRed.Window.Fast.", ns=common+"HuffmanProfile13";
 const points=["namespace "+common+"Compressed\n","namespace "+common+"HuffmanProfile12\n","namespace "+ns+"\n","end "+ns+"\n"].map(marker=>{insist(source.split(marker).length===2,"Original namespace changed: "+marker);return source.indexOf(marker)});
 insist(points.every((n,i)=>!i||points[i-1]<n),"Namespace order");
 const text=source.slice(points[2],points[3]), first=text.indexOf("private theorem part"), close=text.indexOf("theorem closed : ");
 const boards=text.slice(0,first),body=text.slice(first,close),terminal=text.slice(close);
 const hdr="namespace "+ns+"\nopen "+common+"Compressed\nset_option maxHeartbeats 0\nset_option maxRecDepth 20000\n\n",footer="\nend "+ns+"\n",prag="set_option exponentiation.threshold 1024\n";
 const modules={},graph={},declarations={};
 function add(n,deps,s,decl){insist(!modules[n],"Repeated module "+n);modules[n]=s;graph[n]=deps;declarations[n]=decl}
 function imports(deps){return "prelude\n"+deps.map(n=>"import "+n+"\n").join("")+prag+"\n"}
 function make(n,deps,body,decl){add(n,deps,imports(deps)+hdr+body+footer+"\n#print axioms "+ns+"."+decl+"\n",ns+"."+decl)}
 add("GreenH3Core",[],source.slice(0,points[0]),null);
 add("GreenH3Decoder",["GreenH3Core"],"prelude\nimport GreenH3Core\n"+prag+source.slice(points[0],points[1])+"\n#print axioms "+common+"Compressed.packet\n",common+"Compressed.packet");
 const names=[...boards.matchAll(/^private def board(\d+) : Board := .+$/gm)].map(m=>m[1]);
 insist(boards.startsWith(hdr)&&names.length===46&&new Set(names).size===46,"Published board declarations");
 const localBoards=boards.slice(hdr.length);
 insist(localBoards.split("\n").every(s=>s===""||s.startsWith("private def board")),"Unexpected board term");
 const b="GreenH3P13Boards";
 add(b,["GreenH3Decoder"],imports(["GreenH3Decoder"])+hdr+localBoards.replace(/^private def /gm,"def ")+footer,null);
 const terms=[...body.matchAll(/^private theorem part(\d+) : Dead board(\d+) :=\n  ([^\n]+)\n/gm)];
 insist(terms.length===46&&terms.map(t=>t[0]).join("")===body.trimEnd()+"\n","Proof term coverage");
 const emitted=new Set,uses=new Map;let nEdges=0;
 for(const m of terms){
   const i=m[1],term=m[3],name="GreenH3P13Part"+i;
   insist(i===m[2]&&names.includes(i)&&!emitted.has(i),"Board mismatch");
   const literalsRemoved=term.replace(/"(?:\\.|[^"\\])*"/g,'""');
   const sub=[...new Set([...literalsRemoved.matchAll(/\bpart(\d+)\b/g)].map(v=>v[1]))];
   insist(sub.every(j=>emitted.has(j)),"Missing earlier branch "+i);
   nEdges+=sub.length;for(const j of sub)uses.set(j,(uses.get(j)||0)+1);
   make(name,[b,...sub.map(j=>"GreenH3P13Part"+j)],m[0].replace(/^private /,""),"part"+i);emitted.add(i);
 }
 insist(nEdges===45&&emitted.has("0")&&!uses.has("0")&&[...emitted].every(i=>i==="0"||uses.get(i)===1),"The final theorem must reach the original 46 parts once");
 const target="theorem closed : OMA.W315FirstRed.ClosedState 218 (0x5000000400000000000000000000,0x2000000000000000000000000002082000155555500000000000000) :=\n  close _ _ [108,110,82] (by decide +kernel) part0";
 insist(terminal.trim()===target,"Wrong final endpoint");
 make("GreenH3P13Closed",[b,"GreenH3P13Part0"],terminal,"closed");
 return{modules,graph,declarations,parts:terms.map(m=>m[1]),edges:nEdges};
}
const raw = fs.readFileSync(process.argv[2]), out = process.argv[3];
const sha = b => crypto.createHash("sha256").update(b).digest("hex");
if (sha(raw) !== "c83bb34355cf7b695322f14025677319ef513ff5c494c27a427d1f4d090fabfa") throw Error("Original Lean certificate changed");
const {modules,graph,declarations,parts,edges} = splitProfile13(raw.toString("utf8"));
fs.mkdirSync(out);
const inventory={source_sha256:sha(raw),parts,edges,graph,declarations,source_modules:{}};
for (const [name,source] of Object.entries(modules)){
  fs.writeFileSync(path.join(out,name+".lean"),source);
  inventory.source_modules[name] = sha(Buffer.from(source));
}
fs.writeFileSync(path.join(out,"inventory.json"),JSON.stringify(inventory,null,2)+"\n");
