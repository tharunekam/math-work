// node four_facet_graph_replay.js
"use strict";
const r=n=>Array.from({length:n},(_,i)=>i);
const check=(p,s)=>{if(!p)throw Error(s);};
const arrayEq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function faces(n){
  const rows=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let v=0;v<1<<n;v++)
    if(!(v&((1<<i)|(1<<j))))rows.push([i,j,v]);
  return rows;
}
const F=faces(5),lookup=new Map(F.map((q,i)=>[q.toString(),i]));
const dual=r(8).flatMap(u=>r(8).filter(v=>u<v&&(u>>1)!==(v>>1)).map(v=>[u,v]));
const edges4=r(16).flatMap(x=>r(4).filter(i=>!(x&(1<<i))).map(i=>[x,i]));
function horizontal(t,bit){
  const mov=r(4).filter(i=>t.every(s=>(s>>1)!==i));
  return [...mov,t.reduce((x,s)=>x+((s&1)<<(s>>1)),16*bit)];
}
const corners=([i,j,v])=>[v,v^(1<<i),v^(1<<j),v^(1<<i)^(1<<j)];
const endpoints=q=>{const [x,y,z,w]=corners(q);return [[x,y],[x,z],[y,w],[z,w]];};
const boundary=(t,[x,i])=>t.every(s=>(s>>1)!==i&&((x>>(s>>1))&1)===(s&1));
const order=a=>r(5).filter(i=>i!==a).concat(a);
const recode=(p,v)=>p.reduce((x,i,j)=>x+(((v>>j)&1)<<i),0);
const reface=(p,[i,j,v])=>[Math.min(p[i],p[j]),Math.max(p[i],p[j]),recode(p,v)];
let vertexReads=0,facePermutations=0,faceCornerReads=0,boundaryEntries=0,sideFacets=0,faceTransfers=0,axisTransfers=0;
for(let a=0;a<5;a++){
  const p=order(a),inv=r(5).map(i=>p.indexOf(i));
  for(let v=0;v<32;v++){
    check(recode(inv,recode(p,v))===v&&r(5).every(k=>((recode(p,v)>>k)&1)===((v>>inv[k])&1)),"vertex read");
    ++vertexReads;
  }
  for(const q of F){
    const host=reface(p,q);check(lookup.has(host.toString())&&arrayEq(reface(inv,host),q),"face inverse");
    const mapped=endpoints(q).map(e=>e.map(x=>recode(p,x))).map(String).sort();
    check(arrayEq(mapped,endpoints(host).map(String).sort()),"edge flag permutation");++facePermutations;
    for(const x of corners(q)){check(corners(host).includes(recode(p,x)),"empty corner incidence");++faceCornerReads;}
  }
  for(const bit of [0,1]){
    const projected=new Set();
    for(const t of dual){
      const q=horizontal(t,bit),host=reface(p,q);projected.add(host.toString());
      const eligible=edges4.filter(e=>boundary(t,e)).map(([x,i])=>[x+(16*bit),x+(1<<i)+(16*bit)]);
      check(arrayEq(eligible.map(String).sort(),endpoints(q).map(String).sort()),"closure boundary");
      boundaryEntries+=eligible.length;
      for(const i of r(4))if(t.every(u=>(u>>1)!==i)){
        check(host.slice(0,2).includes(p[i]),"axis readback");++axisTransfers;
      }
    }
    const actual=F.filter(([i,j,v])=>i!==a&&j!==a&&((v>>a)&1)===bit);
    check(projected.size===24&&actual.every(q=>projected.has(q.toString())),"ten-facet coverage");
    ++sideFacets;faceTransfers+=projected.size;
  }
}
console.log(JSON.stringify({vertexReads,facePermutations,faceCornerReads,boundaryEntries,coordinateFacets:sideFacets,faceTransfers,axisTransfers},null,2));
