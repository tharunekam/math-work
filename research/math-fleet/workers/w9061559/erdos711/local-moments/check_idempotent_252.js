"use strict";
// node check_idempotent_252.js  (Node 14+). Offsets use m+1,...,m+H.
const rows=[105,120,144,168,175,176,180,200,204,208,210,216,220,225,228,235,240,250,252];
const wanted=[35,95,119,125,140,143,175,215,245,287,323,335,350,351,375,395,431,455];
function demand(b,msg){if(!b)throw Error(msg);}
function egcd(a,b){
  if(b===0n)return [a,1n,0n];
  const [g,u,v]=egcd(b,a%b);
  return [g,v,u-(a/b)*v];
}
let P=1n;
for(let d=1n;d<=252n;d++)P=P/egcd(P,d)[0]*d;
const A=128n*243n*121n*47n, B=P/A;
const [g,inv]=egcd(B,A);
demand(g===1n&&A*B===P,"CRT partition");
const m=B*((inv%A+A)%A);
demand(0n<m&&m<P&&m%A===1n&&m%B===0n&&m*(m-1n)%P===0n,"shift");
const H=525, right=Array(H+1).fill(0), offsets=Array(252).fill(0);
function augment(d,seen){
  const first=d-Number(m%BigInt(d));
  for(let y=first;y<=H;y+=d){
    if(seen.has(y))continue;
    seen.add(y);
    if(!right[y]||augment(right[y],seen)){
      offsets[d-1]=y;right[y]=d;return true;
    }
  }
  return false;
}
for(let d=1;d<=252;d++)demand(augment(d,new Set()),"missing row "+d);
for(const k of [0n,1n,2n]){
  const s=m+k*P, occupied=[];
  for(let y=1;y<=524;y++)
    if(rows.some(d=>(s+BigInt(y))%BigInt(d)===0n))occupied.push(y);
  demand(new Set(rows).size===19&&rows.every(d=>d>=1&&d<=252),"row family");
  demand(occupied.length===18&&String(occupied)===String(wanted),"lower witness");
  demand(new Set(offsets).size===252,"distinct offsets");
  offsets.forEach((y,i)=>demand(Number.isInteger(y)&&y>=1&&y<=525&&
    (s+BigInt(y))%BigInt(i+1)===0n,"upper witness row "+(i+1)));
}
console.log(JSON.stringify({n:252,period:String(P),shift:String(m),ones:[2,3,11,47],
  lowerWidth:524,rows,occupied:wanted,leastWidth:525,checkedLifts:[0,1,2],offsets}));
