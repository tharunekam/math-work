"use strict";
const fs=require("node:fs"), path=require("node:path"),crypto=require("node:crypto");
const dir=__dirname;
const input=process.argv[2] ? path.resolve(process.argv[2]) : path.join(dir,"../prime281/repo/research/math-fleet/workers/w406/zero");
const {arithmetic}=require(path.join(input,"direct/verify_847.cjs"));
const {makeAdaptiveChecker,coverPrices}=require(path.join(input,"frontier/render_adaptive.cjs"));
const {priceAt}=require(path.join(input,"frontier/retune_roots.cjs"));
const {compactPrices}=require("./compact.cjs");
const sha=v=>crypto.createHash("sha1").update("blob "+Buffer.byteLength(v)+"\0").update(v).digest("hex");
let text=fs.readFileSync(process.argv[3] || path.join(dir,"Original.lean"),"utf8");
if(sha(text)!=="66a841f3abaedd6563aa8b94884cfcca37f4f9aa"&&text.endsWith("\n"))text=text.slice(0,-1);
if(sha(text)!=="66a841f3abaedd6563aa8b94884cfcca37f4f9aa")throw Error("source blob");
const direct=JSON.parse(fs.readFileSync(path.join(dir,"positive.json")));
const roots=direct.rows.filter(r=>r.zero);
const output=[],summary=[];
const key=(s)=>[s.level,s.b,s.D,...s.X].join("/");
function exponent(z){for(const k of [7n,13n,17n,19n,31n,61n,89n])if(BigInt(z)<=2n**k-1n)return Number(k);throw Error("no horizon exponent");}
for(const r of roots){
 const root={level:r.l,b:String(r.b),D:r.D,X:r.X.map(String)}, kernel=arithmetic(text);
 const result=makeAdaptiveChecker(kernel,priceAt,coverPrices).prove(root,10000);
 if(!result.ok)throw Error("cannot reconstruct "+key(root));
 let edges=0, rows=0;
 for(const node of result.rows){
  if(node.terminal){if(BigInt(node.s.D)<node.s.X.reduce((x,n)=>x*BigInt(n),6n))throw Error("terminal");continue;}
  const w=compactPrices(node.s,node.p,kernel), kids=kernel.successor(BigInt(node.s.b),BigInt(node.s.D),node.s.X.map(BigInt),BigInt(w.z)).map(([b,D,X])=>({level:node.s.level-1,b:String(b),D:String(D),X:X.map(String)}));
  if(JSON.stringify(kids)!==JSON.stringify(node.children))throw Error("successors");
  let s=node.s;output.push({order:output.length,state:{l:s.level,b:s.b,D:s.D,X:s.X},z:String(w.z),H:String(w.H),e:String(exponent(w.z)),scale:String(w.M),a:w.a.map(String),children:kids.map(key)});
  edges+=kids.length;rows++;
 }
 summary.push({id:r.id,root,states:result.count,term:result.term,priced:rows,edges,arithmetic:kernel.metrics});
 console.log(JSON.stringify(summary.at(-1)));
}
fs.writeFileSync(path.join(dir,'zero.prices.json'),JSON.stringify(output));
fs.writeFileSync(path.join(dir,'closed-zero-roots.json'),JSON.stringify(summary,null,2)+'\n');
