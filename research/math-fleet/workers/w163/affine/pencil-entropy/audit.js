'use strict';
function auditPencil(){
 const assert=(v,s)=>{if(!v)throw Error(s)};
 const par=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
 // Block-first edge coordinates: the three Fano lines through point 1
 // occupy precisely the first nine bits.
 const lines=[];
 for(let a=1;a<8;a++)for(let b=a+1;b<8;b++){
  const L=[a,b,a^b].sort((x,y)=>x-y);
  if(a===L[0]&&b===L[1])lines.push(L);
 }
 assert(lines.length===7&&lines.slice(0,3).every(L=>L.includes(1)),"pencil");
 const edges=lines.flatMap(([a,b,c])=>[[a,b],[a,c],[b,c]]);
 assert(new Set(edges.map(x=>x.join(","))).size===21,"partition");
 const e=(a,b)=>a===0||b===0?0:1<<edges.findIndex(([x,y])=>x===Math.min(a,b)&&y===Math.max(a,b));
 const planes=[];
 for(let i=0;i<7;i++){
  const [a,b]=lines[i];
  for(let z=0;z<8;z++){
   const P=[z,z^a,z^b,z^a^b].sort((x,y)=>x-y);
   if(z!==P[0])continue;
   const ms=P.map((_,k)=>{const [x,y,w]=P.filter((_,j)=>j!==k);return e(x,y)^e(x,w)^e(y,w)});
   assert(ms.reduce((x,y)=>x^y,0)===0,"tetrahedron identity");
   planes.push({i,ms});
  }
 }
 assert(planes.length===14,"affine planes");
 const profiles=Array.from({length:128},()=>new Uint32Array(512));
 let acceptedPairs=0;
 for(let g=0;g<1<<21;g++){
  let z=0,o=0;
  for(const p of planes){
   const a=par(g&p.ms[0]);
   if(par(g&p.ms[1])===a&&par(g&p.ms[2])===a&&par(g&p.ms[3])===a){
    if(a)o|=1<<p.i;else z|=1<<p.i;
   }
  }
  if(z&o)continue;
  const f=127^(z|o),key=g&511;
  for(let s=f;;s=(s-1)&f){profiles[z|s][key]++;acceptedPairs++;if(!s)break;}
 }
 const normals=lines.map(L=>{const ns=Array.from({length:7},(_,i)=>i+1).filter(n=>L.every(a=>par(n&a)===0));assert(ns.length===1,"normal");return ns[0]});
 const image=new Set();
 for(let f=0;f<128;f++){
  let t=0;for(let i=0;i<7;i++){const [a,b,c]=lines[i];t|=(((f>>(a-1))^(f>>(b-1))^(f>>(c-1)))&1)<<i;}image.add(t);
 }
 assert(image.size===16,"Cayley image");
 const classes=[0,0,0];
 for(let t=0;t<128;t++){
  let s=0;for(let i=0;i<7;i++)if(t&(1<<i))s^=normals[i];
  assert((s===0)===image.has(t),"syndrome kernel");
  const k=s===0?0:par(s&1)===0?1:2;classes[k]++;
  const p=profiles[t];
  assert(Math.max(...p)===[1257,1150,1059][k],"conditional maximum");
  assert(p.reduce((x,y)=>x+y,0)===(k===0?325311:321618),"unconditional total");
  assert(p.filter(x=>x>0).length===343,"all admissible pencil keys extend");
  for(let key=0;key<512;key++){
   const forbidden=Array.from({length:3},(_,i)=>((key>>(3*i))&7)===(t&(1<<i)?7:0)).some(Boolean);
   assert((p[key]===0)===forbidden,"pencil support");
  }
 }
 // Independent conditional inclusion-exclusion, eliminating only the
 // twelve free variables. Remaining rows impose affine conditions on key.
 // No graph enumeration used in this second calculation.
 const reps=[0,1,8],receipts=[];
 let residualChecks=0;
 for(const t of reps){
  const sums=new Int32Array(512);
  for(let S=0;S<1<<14;S++){
   const basis=new Int32Array(21),res=[];
   let rank=0,impossible=false;
   for(let i=0;i<14&&!impossible;i++)if(S&(1<<i)){
    const p=planes[i],rhs=((t>>p.i)&1)<<21;
    for(let j=0;j<3;j++){
     let row=p.ms[j]|rhs,placed=false;
     for(let b=20;b>=9;b--)if(row&(1<<b)){
      if(basis[b])row^=basis[b];else{basis[b]=row;rank++;placed=true;break;}
     }
     if(!placed&&row){
      if(row===1<<21){impossible=true;break;}
      res.push(row);
     }
    }
   }
   if(impossible)continue;
   const weight=(par(S)?-1:1)*2**(12-rank);
   for(let key=0;key<512;key++){
    residualChecks++;
    if(res.every(row=>par(row&key)===(row>>>21)))sums[key]+=weight;
   }
  }
  assert(sums.every((x,i)=>x===profiles[t][i]),"independent conditional inclusion-exclusion");
  const max=Math.max(...sums),keys=[];
  for(let k=0;k<512;k++)if(sums[k]===max)keys.push([k&7,(k>>3)&7,k>>6]);
  receipts.push({template:t,max,keys,total:sums.reduce((a,b)=>a+b,0),profile:Array.from(sums)});
 }
 // Verify unique quotient grouping with actual subspaces in dimensions 3..7.
 let groupChecks=0,blockChecks=0;
 for(let m=3;m<=7;m++){
  const N=1<<m,B=[];
  for(let a=1;a<N;a++)for(let b=a+1;b<N;b++)if(b<(a^b))B.push([a,b,a^b]);
  assert(B.length===(N-1)*(N-2)/6,"global block count");
  for(let l=1;l<N;l++){
   const groups=new Map();
   let p=0;
   for(const U of B){
    if(U.includes(l)){p++;continue;}
    const W=[...U,l,...U.map(a=>a^l)].sort((a,b)=>a-b);
    assert(new Set(W).size===7,"direct sum");
    const key=W.join(",");
    groups.set(key,(groups.get(key)??0)+1);blockChecks++;
   }
   assert(p===N/2-1,"pencil size");
   assert(groups.size===(N-2)*(N-4)/24,"quotient group count");
   for(const [key,count] of groups){assert(count===4,"four complementary blocks");groupChecks++;}
  }
 }
 return {normalizedGraphs:1<<21,templateCases:128,acceptedPairs,conditionalProfiles:128*512,classes,independentSubsets:3*(1<<14),residualChecks,groupChecks,blockChecks,receipts};
}
const result=auditPencil();
console.log(JSON.stringify(result));
