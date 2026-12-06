import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

// Independent fraction-free exact implementation, also used to audit the original W110 sources.
function eliminate(rows,products,squares,support,required){
 const I=Array.from({length:13},(_,i)=>i).filter(i=>(support>>i)&1),pos=I.flatMap((v,j)=>(required>>v)&1?[j]:[]),numRows=rows.length;
 const V=[...rows,...squares].map(r=>I.map(i=>BigInt(r[i]))),z=new Set(squares.map((v,i)=>numRows+i));for(const [i,j] of products)if(i===j)z.add(i);
 const abs=q=>q<0n?-q:q;function gcd(a,b){a=abs(a);b=abs(b);while(b){let c=a%b;a=b;b=c}return a}function prim(v){let d=0n;for(const x of v){d=gcd(d,x);if(d===1n)break}return d>1n?v.map(x=>x/d):v}
 function rem(r,b){let h=r;for(const [i,s] of b)if(h[i]!==0n){let a=s[i],v=h[i];h=prim(h.map((e,j)=>e*a-v*s[j]))}return h}
 function basis(indices){let b=[];for(const i of [...indices].sort((x,y)=>x-y)){let h=rem(V[i],b),p=h.findIndex(x=>x!==0n);if(p<0)continue;if(h[p]<0n)h=h.map(x=>-x);b.push([p,h]);b.sort((u,v)=>u[0]-v[0])}return b}
 const memo=new Map();let calls=0,branch=0;
 function solve(zero){++calls;let key=[...zero].sort((a,b)=>a-b).join(",");if(memo.has(key))return memo.get(key);
 function proof(){let b=basis(zero),signs=V.map(v=>{let r=rem(v,b);if(r.every(x=>x===0n))return 0;if(r.every(x=>x>=0n)&&pos.some(i=>r[i]>0n))return 1;if(r.every(x=>x<=0n)&&pos.some(i=>r[i]<0n))return -1;return 2});
 if(signs.slice(0,numRows).includes(-1)||pos.some(k=>signs[I[k]]===0))return true;
 let add=new Set(),next;for(const [i,j] of products){let a=signs[i],c=signs[j];if(a===0||c===0)continue;if(a===1&&c===1)return true;if(a===1)add.add(j);else if(c===1)add.add(i);else if(next===undefined)next=[i,j]}
 if([...add].some(i=>!zero.has(i)))return solve(new Set([...zero,...add]));if(!next)return false;branch++;return solve(new Set([...zero,next[0]]))&&solve(new Set([...zero,next[1]]))}
 let a=proof();memo.set(key,a);return a
 }
 let y=solve(z);return{excluded:y,calls,branch}
}

const expected={
  "0": "d83b65edd58791d1c81eacb545d9592f0890f509915a530ca226686c4ddce326",
  "4": "231f37bda250ab73ccb75f29ff4fde3b70594d83cf0d6036bb098e4f8f6f68cc",
  "8": "c7ecfa6d8e7abbf59f1f4d812cf7cd1517f6d6c05ba93fa1293c998b4b040a4b"
};
function read(p,sha){const raw=readFileSync(new URL(p,import.meta.url));if(createHash("sha256").update(raw).digest("hex")!==sha)throw Error("wrong physical source "+p);return JSON.parse(raw)}
const census=read("../vega-uniform/cycle-envelope/five-cycle-homomorphisms/six-positive-templates.json","aef2a43e97b270eb444249b27778abcf1e142812c03dc41b444f74a767cf199d").maps.map(z=>z.support);
const minimal=census.filter(m=>m.toString(2).replaceAll("0","").length===9);
const report={};
for(const cell of [0,4,8]){
  const packet=read("residual-policy-leaves-C"+String(cell).padStart(2,"0")+".json",expected[cell]);
  let cores=0, tested=0, found=0;
  for(const [path, item] of Object.entries(packet.leaves)) {
    const rows=packet.base.slice();
    for(const [i,mask] of item.splitMasks.entries()) {
      const sign=path[i]==="1"?1:-1;
      rows.push(Array.from({length:13},(_,k)=>sign*(2*((mask>>k)&1)-1)));
    }
    const pairs=[], squares=[];
    for(const term of item.node.terms){
      const coefficient=BigInt(String(term.at(-1)).split("/")[0]);
      if(coefficient<0n)throw Error("negative generator");
      if(coefficient===0n)continue;
      if(term[0]==="square")squares.push(term[1]);
      else if(term[0]!=="density")pairs.push(term.slice(0,2));
    }
    const pending=minimal.filter(m=>!eliminate(rows,pairs,squares,8191,m).excluded);
    cores+=pending.length;
    const survivors=[];
    for(const m of census.filter(k=>pending.some(v=>(k&v)===v))){
      tested++;
      if(!eliminate(rows,pairs,squares,m,m).excluded)survivors.push(m);
    }
    const sorted=a=>a.slice().sort((a,b)=>a-b).join(",");
    if(sorted(survivors)!==sorted(item.candidateSupports))throw Error("original path/mask disagreement "+cell+" "+path);
    found+=survivors.length;
  }
  report[cell]={actualOriginalLeaves:Object.keys(packet.leaves).length,unresolvedMandatoryCores:cores,exactSupportsTested:tested,survivors:found};
}
console.log(JSON.stringify(report,null,2));
