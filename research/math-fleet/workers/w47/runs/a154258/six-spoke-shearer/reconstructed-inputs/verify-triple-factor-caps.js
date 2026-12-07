"use strict";
const fs=require("node:fs"),path=require("node:path");
const {verifyCurveChain}=require("./verify-226-prime.js");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
function primitiveLucas(S,m){
 function fib(n){if(n===0)return [0n,1n];const [a,b]=fib(Math.floor(n/2)),c=a*(2n*b-a),d=a*a+b*b;return n%2?[d,c+d]:[c,d]}
 function primitive(step){let a=1n,b=1n;for(let mask=0;mask<(1<<S.length);mask++){
   let i=step,miss=0;for(let j=0;j<S.length;j++){if(mask&(1<<j))i*=S[j];else miss++}
   const [x,y]=fib(i),L=2n*y-x;if(miss%2)b*=L;else a*=L;
 }if(a%b)throw Error("Nonintegral primitive quotient");return a/b}
 const a=primitive(1);if(m===1)return a;const b=primitive(3);if(b%a)throw Error("Nonintegral second quotient");return b/a;
}
function checkedTripleCaps(read) {
 const inputs=read("triple-factor-inputs.json"),certified=new Set(),capRows=read("triple-factor-caps.json");
 for(const file of inputs.certificate_files)for(const c of read(file)){
   if(certified.has(c.prime)||verifyCurveChain(c.links,c.leaf).root!==c.prime)throw Error("Certificate mismatch "+c.prime);
   certified.add(c.prime);
 }
 for(const name of ["../independent-triple-projections/seven-prime-fibers.json","../independent-triple-projections/five-additional-fibers.json","earlier-triple-projections.json"])for(const row of read(name))certified.add(String(row.prime));
 const screens=read("../coupled-latest/raw/triple_caps.json");
 const key=(S,m)=>S.join(",")+"/"+m;
 const before=new Map(read("support-and-singletons.json").support_caps.flatMap(x=>[[key(x.S,1),x.mode1],[key(x.S,3),x.mode3]]));
 if(capRows.length!==inputs.groups.length||new Set(capRows.map(v=>key(v.S,v.mode))).size!==capRows.length)throw Error("Incomplete supports");
 for(const group of inputs.groups){
   const {S,mode}=group,n=primitiveLucas(S,mode),id=key(S,mode),h=2*mode*S.reduce((a,b)=>a*b,1);
   if(group.index!==h/2||group.reported_candidates.reduce((a,p)=>a*BigInt(p),BigInt(group.remaining_composite??"1"))!==n)throw Error("Invalid exact primitive product "+id);
   const row=capRows.find(v=>key(v.S,v.mode)===id);
   const q=screens.filter(v=>key(v.S,v.m)===id).sort((a,b)=>b.J-a.J)[0];
   if(!q||String(q.tail)!==row.tail||new Set(row.known).size!==row.known.length||row.previous!==before.get(id))throw Error("Incorrect base screen "+id);
   let r=n;
   for(const p0 of row.known){const p=BigInt(p0);
     if(!certified.has(p0)||r%p!==0n||p%BigInt(h)!==1n||!(p%5n===1n||p%5n===4n))throw Error("Unknown divisor "+id);
     while(r%p===0n)r/=p;
   }
   const possibleSmall=q.quotient_hits.map(String).filter(p=>r%BigInt(p)===0n);
   const residual=r.toString();let large=0;
   while(r>=BigInt(row.tail)){large++;r/=BigInt(row.tail)}
   const result=Math.min(row.previous,row.known.length+possibleSmall.length+large);
   if(result!==row.cap||row.tail_factors_at_most!==large||row.residual!==residual||JSON.stringify(possibleSmall)!==JSON.stringify(row.unaccounted_screen_hits))throw Error("Remaining factor count mismatch "+id);
 }
 return capRows;
}
module.exports={primitiveLucas,checkedTripleCaps};
if(require.main===module){const z=checkedTripleCaps(read);console.log(z.filter(v=>v.cap<v.previous).length+" sharper triple caps");}
