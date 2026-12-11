function experiment(){
const assert=(b,m)=>{if(!b)throw Error(m)}, sq=x=>x*x, gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a}, dot=(v,w)=>v[0]*w[0]+v[1]*w[1];
let seed=3193265;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
function words(B,g){let a=[[]];for(let i=0;i<g;i++)a=a.flatMap(w=>Array.from({length:(B+1)**2},(_,j)=>[...w,[j%(B+1),Math.floor(j/(B+1))]]));return a}
function model(B,ms){
 const W=words(B,ms.length),Q=ms.reduce((p,m)=>p*BigInt(m),1n),weights=ms.map(m=>Q/BigInt(m)),coords=W.map(w=>[0,1].map(k=>w.reduce((s,v,i)=>s+BigInt(v[k])*weights[i],0n)));
 assert(new Set(coords.map(String)).size===W.length,"injective");
 const distance=(a,b)=>sq(coords[a][0]-coords[b][0])+sq(coords[a][1]-coords[b][1]);
 const c=4*B*B, anchor=ms.length-1, cap=BigInt(c)*weights.reduce((sum,w,i)=>i===anchor?sum:sum+w/BigInt(ms[anchor]),0n), dominant=BigInt(ms[anchor])>cap;
 // cap uses Q/(m_i*m_j) in the anchor row.
 const gram=(a,b)=>{const d=W[a].map((v,i)=>v.map((x,k)=>x-W[b][i][k]));return d.flatMap((v,i)=>d.slice(i).map(w=>dot(v,w))).join(",")};
 return {B,ms,W,Q,weights,coords,distance,gram,dominant,cap,anchor};
}
function mask(M,n){const ids=Array.from({length:M.W.length},(_,i)=>i);for(let i=ids.length-1;i>0;i--){let j=rnd(i+1);[ids[i],ids[j]]=[ids[j],ids[i]]}return [ids.slice(0,n),ids.slice(n,2*n)]}
function opt(M,A,B,trials){
 A=A.slice(); B=B.slice();const occ=new Set([...A,...B]),h=new Map;const add=(d,t)=>{let v=(h.get(d)||0)+t;if(v===0)h.delete(d);else h.set(d,v)};
 for(const a of A)for(const b of B)add(M.distance(a,b),1);
 const initial=h.size;let accepts=0,improves=0;
 for(let t=0;t<trials;t++){
 const [L,R]=rnd(2)?[A,B]:[B,A],i=rnd(L.length),old=L[i],v=rnd(M.W.length);if(occ.has(v))continue;
 const oldK=h.size;for(const r of R){add(M.distance(old,r),-1);add(M.distance(v,r),1)}
 if(h.size<=oldK){if(h.size<oldK)improves++;accepts++;occ.delete(old);occ.add(v);L[i]=v}else for(const r of R){add(M.distance(v,r),-1);add(M.distance(old,r),1)}
 }
 return {A,B,initial,final:h.size,accepts,improves};
}
function audit(M,A,B){
 assert(new Set([...A,...B]).size===A.length+B.length&&A.length===B.length,"disjoint balance");const h=new Map,gramsets=new Map,signature=new Map, row=M.anchor, pins=[];let G=0n,checks=0,maxAnchorFiber=0,maxSelected=0,allActive=0;const radius=[...A,...B].reduce((m,a)=>{let s=sq(M.coords[a][0])+sq(M.coords[a][1]);return m>s?m:s},0n);
 for(let i=0;i<M.ms.length;i++)if(new Set([...A,...B].map(a=>M.W[a][i].join(","))).size>1)allActive++;
 for(const [L,R] of [[A,B],[B,A]])for(const a of L){
  const pin=new Set,ah=new Map;let selected=0;
  for(const b of R){let d=M.distance(a,b);pin.add(d);if(M.W[a][row].join(",")!==M.W[b][row].join(",")){selected++;ah.set(d,(ah.get(d)||0)+1)}}
  maxSelected=Math.max(maxSelected,selected);maxAnchorFiber=Math.max(maxAnchorFiber,...ah.values());pins.push(pin.size);
 }
 for(const a of A)for(const b of B){
  const d=M.distance(a,b);assert(d>0n,"zero");
  // Separate expanded local Gram evaluation, no coordinate differences.
  let D=0n;const diff=M.W[a].map((v,i)=>v.map((x,k)=>x-M.W[b][i][k]));
  for(let i=0;i<M.ms.length;i++)for(let j=0;j<M.ms.length;j++)D+=BigInt(dot(diff[i],diff[j]))*M.weights[i]*M.weights[j];
  assert(D===d,"expanded replay");checks++;
  const s=diff.map(v=>dot(v,v)).join(",");if(signature.has(d))assert(signature.get(d)===s,"signature decoding");else signature.set(d,s);
  h.set(d,(h.get(d)||0)+1); G=gcd(G,d);
  if(!gramsets.has(d))gramsets.set(d,new Set);gramsets.get(d).add(M.gram(a,b));
 }
 let multiGram=0,maxGram=0;for(const gs of gramsets.values()){if(gs.size>1)multiGram++;maxGram=Math.max(maxGram,gs.size)}
 if(M.dominant&&allActive===M.ms.length){assert(2*maxSelected>=A.length,"active anchor");assert(maxAnchorFiber<=4*(M.B+1),"loose anchor capacity");if(M.B===1)assert(maxAnchorFiber<=4,"binary bound");assert(h.size*8>=A.length||M.B!==1,"linear bound")}
 return {K:h.size,primitive:G===1n,gcd:String(G),radius2:String(radius),minPin:Math.min(...pins),maxPin:Math.max(...pins),maxFiber:Math.max(...h.values()),multiGram,maxGram,dominant:M.dominant,anchorCap:String(M.cap),maxSelected,maxAnchorFiber,activeRows:allActive,checks};
}
const scopes=[
 [1,[5,17,29],[5,17,1009],8],[1,[5,17,29],[5,17,1009],16],
 [2,[17,29,41],[17,29,1009],24],[2,[17,29,41],[17,29,1009],64],
 [1,[5,13,17,29,37],[5,13,17,29,1000000009],32],
 [1,[5,13,17,29,37],[5,13,17,29,1000000009],64]
];let results=[];
for(const [B,m,c,n] of scopes){let M=model(B,m),C=model(B,c),[a,b]=mask(M,n),o=opt(M,a,b,1500);let before=audit(M,a,b),after=audit(M,o.A,o.B),control=audit(C,o.A,o.B);assert(o.final===after.K,"incremental mismatch");results.push({B,m,c,n,initialA:a,initialB:b,A:o.A,Bmask:o.B,trials:1500,accepts:o.accepts,improves:o.improves,before,after,control})}
return results;
}
console.log(JSON.stringify(experiment(),null,2));
