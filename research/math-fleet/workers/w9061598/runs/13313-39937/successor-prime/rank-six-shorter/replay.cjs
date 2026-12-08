"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {readRows}=require("../rank-six-prefix36-inputs/decode.cjs");
const {continuations}=require("../rank-six-34-continuations/replay.cjs");
const {tighten}=require("../rank-six-34-directed/replay.cjs");
const {extendKnown}=require("./extend-known.cjs");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
const raw=fs.readFileSync(path.join(__dirname,"../wide-fixed-rank-tail.cjs"),"utf8").split("module.exports")[0];
assert.equal(raw.split("const rFloor=1n<<48n").length,2);
const make=Function(raw.replace("const rFloor=1n<<48n","const rFloor=1n<<51n")+"\nreturn makeWideTail")();
const makeModel=()=>make({rank:6,minRRoot:2**56});
const boundCode=fs.readFileSync(path.join(__dirname,"../rank-six-34-boundaries/replay.cjs"),"utf8");
const examine=Function(boundCode.slice(boundCode.indexOf("function examine34"),boundCode.indexOf("const raw=fs"))+"\nreturn examine34")();
const all=readRows();
for(const size of [32,33]){
 const initial=all.filter(x=>x.length===size),model=makeModel(),bounds=examine(initial,model,0,initial.length);
 const raw=continuations(initial,model,bounds),direct=tighten(initial,model,bounds,raw),stats={excluded:0,namedOnly:0,symbolicOnly:0,both:0,namedOccurrences:0};
 for(const z of direct.records){stats[z.named.length?(z.forms.length?"both":"namedOnly"):(z.forms.length?"symbolicOnly":"excluded")]++;stats.namedOccurrences+=z.named.length;}
 assert.deepEqual({rank:size,bounds,direct,stats},read("first-"+size+".json"));
 let inputs=direct.records.flatMap(z=>z.named.map(q=>({origin:[size,z.i],suffix:[q],row:[...initial[z.i].map(String),q],minimum:String(BigInt(q)+1n)})));
 for(let level=2;size+level-1<35;level++){
  const dir="level"+level+"-"+size;if(!fs.existsSync(path.join(__dirname,dir))){if(process.argv.includes("--complete"))throw Error("missing "+dir);break}
  let cursor=0;const next=[];
  for(const name of fs.readdirSync(path.join(__dirname,dir)).filter(x=>/^range-\d+\.json$/.test(x)).sort()){
   const start=Number(name.match(/\d+/)[0]);assert.equal(start,cursor);
   const subset=inputs.slice(start,start+64),o=extendKnown(subset,makeModel(),continuations,tighten);assert.deepEqual(o,read(dir+"/"+name));
   for(const z of o.rows)for(const q of z.named||[])next.push({origin:z.origin,suffix:[...z.suffix,q],row:[...z.row,q],minimum:String(BigInt(q)+1n)});
   cursor+=subset.length;
  }
  if(process.argv.includes("--complete"))assert.equal(cursor,inputs.length);
  console.log("prefix",size,"level",level,"verified",cursor,"of",inputs.length,"next numeric",next.length);inputs=next;
 }
}
