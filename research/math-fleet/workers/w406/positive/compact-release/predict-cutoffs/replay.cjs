#!/usr/bin/env node
// Replay the recorded W114 mixed tree. The observer only receives original decoder data.
"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const Module = require("node:module");
const root = process.argv[2] ?? ".";
const source = path.resolve(root,"research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/numerical");
const working = path.resolve(root,"research/math-fleet/workers/w406");
const file = path.join(source,"47-degree-replay.cjs");
const readerSrc = fs.readFileSync(file,"utf8");
const blob = str => crypto.createHash("sha1").update("blob "+Buffer.byteLength(str)+"\0").update(str).digest("hex");
if(blob(readerSrc)!=="901a5273ac2c776c8e0540cbc5f5921e53c18df6") throw Error("Original degree reader changed");
const needle="    const children=eligible.filter(t=>t.q<z).map(t=>({", hook="    if(this.observe)this.observe(st,parent,{b,rows,eligible,tag,literal,mode,H,scale,floor,twice,z});";
if(readerSrc.split(needle).length!==2)throw Error("Ambiguous original step");
const observed = new Module(file,module);
observed.filename=file;
observed.paths=Module._nodeModulePaths(source);
observed._compile(readerSrc.replace(needle,hook+"\n"+needle),file);
const {DegreeReader,pricesFor} = observed.exports;
const math = require(path.join(source,"high_horizon.cjs"));
const {check} = require(path.join(source,"high47.cjs"));
const {arithmetic} = require(path.join(working,"zero/direct/verify_847.cjs"));
const packet = fs.readFileSync(path.join(source,"47-degree-v2.lean"),"utf8");
const meta = JSON.parse(fs.readFileSync(path.join(source,"47-degree-v2-cursors.json"),"utf8"));
const lean = fs.readFileSync(path.join(working,"positive/compact-release/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.lean"),"utf8");
if(blob(packet)!=="55cc2f51e4ea2e0e7de456c96ecf1d8aac56a8b6" || blob(lean)!=="1b3985e50498631e397e37f39416d84b1b78d6ef")throw Error("Pinned proof or packet changed");
function replayPredictor(reader,math,pricesFor,checkPositive,ar){
  const stats={nodes:0,priced:0,terminal:0,positive:0,edges:0,changed_cutoffs:0,changed_prices:0,tried:0,max_degree:0,literal_rows:0,max_horizon:"0",budgetMiss:0};
  const proposed=(state,args)=>{
    const {b,rows,eligible,literal,mode,H,scale,floor,twice}=args;
    if(literal)stats.literal_rows++;
    for(let j=0;j<=Math.min(12,eligible.length);j++){
      const z=j?eligible[j-1].q+1n:b+1n;
      const e=[7,13,17,19,31,61,89].find(e=>(1n<<BigInt(e))-1n>=z);
      if(e===undefined)throw Error("Mersenne exponent outside the Lean source");
      const p=literal?(state.c?[]:[floor]).concat(literal.map(n=>n+floor)):pricesFor(state,rows,z,H,scale,floor,mode);
      stats.tried++;
      if(!math.budget(state,twice,scale,z,H,e,p))continue;
      if(literal&&rows.some(r=>r.q>=z&&(r.j||r.indices.length)&&r.indices.reduce((a,i)=>a+p[i+1],BigInt(r.j)*p[0])*(r.q-1n)<2n*scale))continue;
      return {j,z,e,p};}
    return null;
  };
  let chosen;const exceptions=[];
  reader.observe=(s,parent,args)=>{chosen=proposed(s,args)};
  const stack=[[{level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},null,[13n,19n,31n,43n,47n]]];
  while(stack.length){
    const [st,parent,xs]=stack.pop();chosen=null;
    const old=reader.step(st,parent);
    stats.nodes++;
    if(st.c)stats.positive++;
    if(old.terminal){if(chosen||2n*3n**BigInt(st.c+1)*xs.reduce((a,b)=>a*b,1n)>BigInt(st.D))throw Error("Terminal mismatch");stats.terminal++;continue}
    if(chosen && chosen.j!==old.children.length)throw Error("Unpredicted eligible degree "+JSON.stringify(st));
    if(!chosen){
      exceptions.push({index:reader.index-1,z:String(old.z)});
      chosen={j:old.children.length,z:BigInt(old.z),e:old.e,p:[old.rate,...old.costs].map(BigInt)};
    }
    const {j,z,e,p}=chosen,w={...old,z:String(z),e,rate:String(p[0]),costs:p.slice(1).map(String)};
    const nativePosition=new Map(st.X.map((f,i)=>[String(f),i]));
    if(st.c) {
      if(!checkPositive(st,w))throw Error("Invalid predicted positive row at "+JSON.stringify(st));
    }else{
      const costs=xs.map(f=>p[1+nativePosition.get(String(f))]);
      const bad=ar.price(BigInt(st.b),BigInt(st.D),xs,z,BigInt(w.H),BigInt(w.scale),costs);
      if(bad)throw Error("Predicted zero price failed "+bad+" "+JSON.stringify(st));
    }
    const actual=st.c?old.children.map(k=>[BigInt(k.b),BigInt(k.D),k.X.map(BigInt)]):ar.successor(BigInt(st.b),BigInt(st.D),xs,z);
    const map=new Map(actual.map(k=>[String(k[0]),k]));
    if(map.size!==j)throw Error("Lost a genuine successor");
    for(let i=j-1;i>=0;i--){
      const c=old.children[i],k=map.get(String(c.b));
      if(!k||k[1]!==BigInt(c.D)||k[2].map(String).sort().join()!==c.X.map(String).sort().join())throw Error("Changed exact successor at "+JSON.stringify(st));
      stack.push([c,old.z,k[2]]);
    }
    stats.priced++;stats.edges+=j;stats.max_degree=Math.max(stats.max_degree,j);
    if(String(z)!==String(old.z))stats.changed_cutoffs++;
    if(p.map(String).join()!==[old.rate,...old.costs].map(String).join())stats.changed_prices++;
    if(BigInt(old.H)>BigInt(stats.max_horizon))stats.max_horizon=String(old.H);
  }
  if(stats.nodes!==369516||stats.edges+1!==stats.nodes||stats.priced!==278368||reader.index!==278368)throw Error("Incomplete full original trace");
  return {stats,native_zero_integer_checks:ar.metrics,end:reader.position(),exceptions};
}
const result=replayPredictor(new DegreeReader(packet,meta),math,pricesFor,check,arithmetic(lean));
console.log(JSON.stringify(result,null,2));
