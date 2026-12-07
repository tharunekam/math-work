"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const rec=read("weighted-source-chains.json"),walk=read("rank-six-34-low.json");
const A=(13313n**64n+1n)/2n,B=(39937n**64n+1n)/2n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
for(const [i,N] of [A,B,C].entries()){
 const L=N.toString(2).length,W=L+3,results=[-N,N].map(x=>{
  let high=0,at=0;
  for(let m=1;m<=W;m++){const M=1n<<BigInt(m),r=(x%M+M)%M;
   assert.ok(r>0n);const delta=m-(r.toString(2).length-1);if(delta>high){high=delta;at=m}}
  return {high,at};
 });
 assert.deepEqual({name:["A","B","C"][i],L,W,minus:results[0],plus:results[1],
  chainCap:Math.floor((2*(L+1+results[0].high))/3)},rec.layers[i]);
}
function exactTipMax(row,rank){
 const bases=[1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n,...(rank===6?[10321n]:[])],M=1n<<64n;
 const tries=bases.map(b=>{let x=b%(4n*M),seen=new Set(),tree={};while(!seen.has(x)){seen.add(x);let bits=(M-(x+3n)/4n)%M,node=tree;for(let i=0;i<64;i++){const bit=Number(bits&1n);node[bit]??={};node=node[bit];bits>>=1n}x=x*x%(4n*M)}if(x!==1n)throw Error("orbit");return tree});
 let tips=[31,223,607];for(const q of row)tips=[...tips.filter(p=>(q+1)%p!==0),q];
 const products=[1n];for(const p of tips){const len=products.length,B=BigInt(p);for(let i=0;i<len;i++)products.push(products[i]*B%M)}
 const maxima=tries.map(tree=>{let high=0;for(const d of products){
   let node=tree,a=Number(d&0xffffffffn)>>>0,b=Number(d>>32n)>>>0,k=0;
   while(k<64){const next=node[(k<32?a:b)&1];if(!next)break;node=next;if(k<32)a>>>=1;else b>>>=1;k++}
   if(k===64)throw Error("modulus too small");if(k>high)high=k;
  }return high});
 const val=q=>{let x=BigInt(q)+1n,k=0;while(x%2n===0n){x/=2n;k++}return k};
 const low=[3,5,7,19,31,223,607,...row].reduce((a,b)=>a+val(b),0),sum=low+6+8+438+490+maxima.reduce((a,b)=>a+b,0);
 return {low,moments:maxima,sum,addC:sum+1523,addCandB:sum+1523+490,addCandA:sum+1523+438}
}
assert.deepEqual(walk.boundary32.map(r=>exactTipMax(r,6)),rec.rank_six_terminal_32);
assert.ok(rec.rank_six_terminal_32.every(r=>r.sum+rec.layers[2].chainCap<3329));
console.log("All dyadic residue columns and 25 exact word bounds reproduced.");
