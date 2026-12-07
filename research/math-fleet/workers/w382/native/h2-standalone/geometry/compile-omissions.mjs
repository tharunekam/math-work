import { writeFileSync } from "node:fs";
import { canonicalInputs } from "./omission-inputs.mjs";

function shapeCensus(words,nodes){
 const blockMask=(1<<22)-1,truth=new Int8Array(1<<22),rules=[];
 function possible(av){if(truth[av])return truth[av]>0;let i=nodes.length+1;while(i>=2){const [j,x,y]=nodes[i-2];i=av&(1<<j)?y:x;}truth[av]=i?1:-1;return i===1;}
 const pop=x=>{let n=0;while(x){x&=x-1;n++;}return n};
 for(let d=1;3*d<67;d++)for(let a=0;a<45&&a+3*d<67;a++){const xs=[a,a+d,a+2*d,a+3*d],left=xs.filter(x=>x<45),right=xs.filter(x=>x>=45);
 if(right.length!==2&&right.length!==3)continue;let l=0,h=0,r=0;for(const x of left){if(x<32)l|=1<<x;else h|=1<<(x-32);}for(const x of right)r|=1<<(x-45);rules.push({l,h,r,a,d,id:rules.length,pts:right.map(x=>x-45)});}
 const states=[null],interner=new Map(),roots=[],seen=new Map();let excluded=0;
 for(const word of words){const L=BigInt(word);let forbidden=0n;for(let d=1n;d<30n;d++)forbidden|=(L<<d)&(L<<(2n*d))&(L<<(3n*d));const mask=blockMask^Number((forbidden>>45n)&BigInt(blockMask));
 if(!possible(mask)){roots.push(0);excluded++;continue;}
 const lo=word>>>0,hi=Math.floor(word/2**32),es=rules.filter(e=>(lo&e.l)===e.l&&(hi&e.h)===e.h&&(mask&e.r)===e.r);
 es.sort((a,b)=>pop(a.r)-pop(b.r)||a.r-b.r);seen.clear();
 function solve(av){if(seen.has(av))return seen.get(av);
 if(!possible(av)){seen.set(av,0);return 0;}
 const rule=es.find(e=>(av&e.r)===e.r);if(!rule){seen.set(av,-1);return -1;}
 const children=[];for(const j of rule.pts){const q=solve(av^(1<<j));if(q<0){seen.set(av,-1);return -1;}children.push(q);}
 const tuple=[rule.id,...children],k=tuple.join(',');let id=interner.get(k);if(id===undefined){id=states.length;states.push(tuple);interner.set(k,id);}
 seen.set(av,id);return id;}
 const root=solve(mask);roots.push(root);if(root>=0)excluded++;}
 const needed=new Set();function keep(i){if(i<=0||needed.has(i))return;needed.add(i);for(const q of states[i].slice(1))keep(q);}for(const r of roots)keep(r);
 const ids=[...needed].sort((a,b)=>a-b),map=new Map([[0,0],[-1,-1]]);const table=ids.map((id,i)=>{const [r,...kids]=states[id];const mapped=kids.map(j=>map.get(j));if(mapped.some(j=>j===undefined))throw Error('order');map.set(id,i+1);return [r,...mapped]});
 const resultRoots=roots.map(i=>map.get(i));const bytes=v=>v<128?1:v<16384?2:3,hist=new Map();for(const v of resultRoots)hist.set(v,(hist.get(v)??0)+1);
 return {roots:resultRoots,table,stats:{physical:words.length,excluded,uncovered:words.length-excluded,shapes:table.length,distinct_root_shapes:hist.size,
     dictionary_uleb_bytes:table.reduce((s,r)=>s+r.reduce((k,n)=>k+bytes(n),0),0),root_uleb_bytes:resultRoots.reduce((s,n)=>s+bytes(n+1),0),largest_classes:[...hist.entries()].sort((a,b)=>b[1]-a[1]).slice(0,13)},rules:rules.map(x=>[x.a,x.d,...x.pts])};
}


function uleb128(values) {
  const result=[];
  for(let value of values) {
    while(value>=128){result.push(128+(value&127));value=Math.floor(value/128);}
    result.push(value);
  }
  return Uint8Array.from(result);
}

const { words, diagram }=canonicalInputs();
const { table, roots, stats }=shapeCensus(words,diagram);
writeFileSync(new URL("./near19-omissions.bin",import.meta.url),uleb128(table.flat()));
writeFileSync(new URL("./near19-roots.bin",import.meta.url),uleb128(roots.map(r=>r+1)));
console.log(JSON.stringify(stats,null,2));
