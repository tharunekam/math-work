"use strict";
function ordinaryFourteen(){
const pc=m=>{let c=0;for(;m;m&=m-1)c++;return c};
const range=(n,k)=>Array.from({length:(1<<n)},(_,i)=>i).filter(x=>pc(x)===k);
const t=range(6,3),b=range(6,2),tetra=range(6,4).map(q=>t.reduce((r,s,i)=>r+((s&q)===s ? 1<<i:0),0));
const small = b.map(s=>t.reduce((r,x,i)=>r+((x&s)===s?1<<i:0),0));
let families=[];
for(const f of range(20,14)){if(tetra.every(q=>(f&q)!==q))families.push(f)}
const perm=(a)=>a.length?a.flatMap(u=>perm(a.filter(v=>v!==u)).map(t=>[u,...t])):[[]];
const ps=perm([0,1,2,3,4,5]);const rep=families[0];const orbit=new Set(ps.map(p=> t.reduce((v,s,i)=>{if(!(rep>>i&1))return v;const bit=b=>b.reduce((m,j)=>m+(s>>j&1?1<<p[j]:0),0);return v|(1<<t.indexOf(bit([0,1,2,3,4,5])));},0)));
if(families.length!==orbit.size||families.some(x=>!orbit.has(x)))throw Error("orbit");
const hits=k=>range(15,k).filter(x=>{const covered=small.reduce((all,mask,j)=>all|(x>>j&1?mask:0),0);return (covered&rep)===rep});
return {tested:38760,types:families.length,representative:rep,orbit:orbit.size,permutationCount:ps.length,minimumHits:[0,1,2,3,4,5,6].map(k=>hits(k).length),firstSixPairWord:hits(6)[0],firstSixPairs:b.filter((_,i)=>hits(6)[0]>>i&1),maskConvention:'increasing six-bit vertex masks'};
}
function coverCensus(){
 const pc=m=>{let c=0;for(;m;m&=m-1)c++;return c};
 const masks=(n,k)=>Array.from({length:2**n},(_,v)=>v).filter(v=>pc(v)===k);
 const pairs=masks(6,2),ts=masks(6,3);
 const quads=masks(6,4).map(s=>ts.reduce((a,t,i)=>a+((t&s)===t?1<<i:0),0));
 const hit=ts.map(t=>pairs.reduce((a,x,i)=>a+((x&t)===x?1<<i:0),0));
 const sums=[]; 
 for(let m=0;m<=5;m++){
  let nodes=0,bound=0,feasible=0,max=0,pruned=0,failed=0;
  const threshold=4+2*m;
  for(const g of masks(15,m)){let visits=0;const seen=new Set();
   function rec(word){if(seen.has(word))return;seen.add(word);visits++;const e=pc(word);
    if(e<threshold){pruned++;return}
    const q=quads.find(d=>(word&d)===d);
    if(q===undefined){feasible++;max=Math.max(max,e);return}
    bound++;for(let t=q;t;t&=t-1)rec(word^(t&-t));
   }
   const start=hit.reduce((a,u,i)=>a+((g&u)?1<<i:0),0);
   rec(start);nodes+=visits;
  }
  sums.push({m,threshold,nodes,branchNodes:bound,pruned,feasible,max});
 }
 return sums;
}
function verify(){const extremal=ordinaryFourteen(),envelope=coverCensus();if(extremal.types!==30||extremal.minimumHits.join(",")!=="0,0,0,0,0,0,25"||envelope.map(t=>t.feasible).join(",")!=="0,0,0,180,240,0") throw Error("incorrect certificate");return {extremal,envelope};}
if(typeof module!=="undefined" && require.main===module) console.log(JSON.stringify(verify(),null,2));
