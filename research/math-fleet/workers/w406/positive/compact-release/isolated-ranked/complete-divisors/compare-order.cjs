#!/usr/bin/env node
"use strict";
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),child=require("node:child_process");
const work=process.argv[2];if(!work)throw Error("Usage: node compare-order.cjs <math-work checkout>");
const ref="80e57453c2b7e6a895dbc10b97de70324f2406bf",file="research/math-fleet/workers/w406/positive/compact-release/isolated-ranked/complete-divisors/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.lean";
const source=child.execFileSync("git",["-C",work,"show",ref+":"+file],{encoding:"utf8",maxBuffer:2000000});
const input=fs.readFileSync(path.join(__dirname,"residual-query-weights.b64"),"utf8").trim(),bits=Buffer.from(input,"base64");
if(crypto.createHash("sha256").update(input).digest("hex")!=="54ebafd8587ca97116a4f2de14472278d67b2bdcc6302f164024e36138c70a25")throw Error("weighted census digest");
let cursor=0,prev=0n;function read(){let n=0n,shift=0n;while(cursor<bits.length){const b=bits[cursor++];n+=BigInt(b&127)<<shift;if(b<128)return n;shift+=7n;}throw Error("incomplete ULEB128");}
const entries=[];while(cursor<bits.length){prev+=read();const v=read();if(v>BigInt(Number.MAX_SAFE_INTEGER))throw Error("invalid weight");entries.push([String(prev),Number(v)]);}
if(entries.length!==62951||entries.reduce((n,e)=>n+Math.floor(e[1]/2),0)!==18072870)throw Error("incomplete query census");
function wordBench(entries, source, proposals, count=100000) {
 const get=(n,re,s=source)=>{const m=s.match(re);if(!m)throw Error("missing "+n);return m[1];},loc=get("bins",/private def w47FactorBins : Array ℕ := #\[([\s\S]*?)\]/).split(",").map(z=>BigInt(z.trim()));
 const def=source.slice(source.indexOf("private def parentRetained"),source.indexOf("private def isComp (q"));
 const glob=BigInt(get("global",/let h := Nat.gcd q (0x[\da-f]+)/,def)),splits=[...def.matchAll(/hasProper q \(Nat.gcd q (0x[\da-f]+)\)/g)].map(v=>BigInt(v[1]));
 const keep=new Set([...def.split("private def w47Residual")[0].matchAll(/Nat.beq q (\d+)/g)].map(i=>BigInt(i[1])));
 const G=(a,b)=>{while(b){[a,b]=[b,a%b];}return a};
 const profiles=[{name:"current",conf:null},{name:"shared_first",conf:null},...proposals.filter(q=>[30,53,63].includes(q.bound)).flatMap(t=>["small_gcd","word_mod"].map(name=>({name:name+"_"+t.bound,conf:t})))];
 const functions=profiles.map(({name,conf})=>{
  const fs=conf?.factors.map(BigInt),w=conf?BigInt(conf.product):0n,reverse=name==="shared_first",type=name.startsWith("small_gcd")?"single":name.startsWith("word_mod")?"multiple":null;
  return q=>{
   if(keep.has(q))return false;
   if(type==="multiple"&&fs.some(p=>q>p&&q%p===0n))return true;
   if(type==="single"){const u=G(q,w);if(1n<u&&u<q)return true;}
   const y=loc[Number(q%251n)],a=G(q,reverse?glob:y);if(1n<a&&a<q)return true;
   const b=G(q,reverse?y:glob);if(1n<b&&b<q)return true;
   return (a===q||b===q)&&splits.some(w=>{const d=G(q,w);return 1n<d&&d<q;});
  };
 });
 const rows=entries.map(([q,n])=>({q:BigInt(q),count:Math.floor(n/2),truth:n%2===1})),total=rows.reduce((a,b)=>a+b.count,0), sample=[],expected=[];
 for(let j=0,sofar=0,i=0;j<count;j++){let at=Math.floor((j+0.5)*total/count);while(at>=sofar+rows[i].count){sofar+=rows[i].count;i++;}sample.push(rows[i].q);expected.push(rows[i].truth);}
 let seed=70123;for(let i=count-1;i>0;i--){seed=(Math.imul(1664525,seed)+1013904223)>>>0;const j=seed%(i+1);[sample[i],sample[j]]=[sample[j],sample[i]];[expected[i],expected[j]]=[expected[j],expected[i]];}
 const outcomes=[];
 for(let i=0;i<functions.length;i++){let n=0;for(const r of rows)if(functions[i](r.q)!==r.truth)throw Error("disagreement "+profiles[i].name+" "+r.q);}
 for(let round=0;round<3;round++){const out={};for(let j=0;j<profiles.length;j++){
   const k=(j+round*3)%profiles.length,start=Date.now();let trues=0;for(let i=0;i<count;i++){const v=functions[k](sample[i]);if(v!==expected[i])throw Error("changed sampled value");if(v)trues++;}out[profiles[k].name]={ms:Date.now()-start,trues};
  }outcomes.push(out);}
 return {scope:"V8 weighted numerical comparison only; actual Lean kernel allocation and stock wall time are independent.",distinct_non_small_inputs:rows.length,all_non_small_calls:total,sample_size:count,seed:70123,rounds:outcomes};
}
console.log(JSON.stringify(wordBench(entries,source,require("./comparison.json").modulus_groups),null,2));
