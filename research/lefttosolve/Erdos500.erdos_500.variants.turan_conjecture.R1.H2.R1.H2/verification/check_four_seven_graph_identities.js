"use strict";
// Run with node check_four_seven_graph_identities.js.
// Input coordinate table from W390SevenStats.lean Git blob 0bca84182a8160325013bcb18970f8ba5e2f1963.
function verifyFourMoments() {
  const rows = [];
  for (let n = 1; n <= 5; n++) {
    const triples = [];
    for (let a=0;a<n;a++) for(let b=a+1;b<n;b++) for(let c=b+1;c<n;c++) triples.push((1<<a)|(1<<b)|(1<<c));
    const slots = [];
    for(let a=0;a<n;a++) for(let b=0;b<n;b++) for(let c=0;c<n;c++) for(let d=0;d<n;d++){
      const s=[a,b,c,d];
      slots.push(s.map((_,i)=>s.reduce((z,v,j)=>i===j?z:z|(1<<v),0)));
    }
    let maps=0, collisionMaps=0;
    for(let h=0;h<(1<<triples.length);h++){
      const edges = new Set(triples.filter((_,i)=>((h>>i)&1)===1));
      let first=0,pairs=0,deg2=0;
      for(const fs of slots){
        const k=fs.reduce((v,T)=>v+Number(edges.has(T)),0);
        first+=k; pairs+=k*(k-1)/2; maps++;
      }
      for(let a=0;a<n;a++) for(let b=0;b<n;b++){
        let q=0;
        for(let c=0;c<n;c++) q+=Number(edges.has((1<<a)|(1<<b)|(1<<c)));
        deg2+=q*q;
      }
      if(first!==24*edges.size*n || pairs!==6*deg2 || n*n*deg2<36*edges.size**2) throw Error("moments "+[n,h,first,pairs,deg2]);
      collisionMaps += n**4-n*(n-1)*(n-2)*(n-3);
    }
    rows.push({n,graphs:1<<triples.length,maps,collisionMaps});
  }
  return rows;
}

function verifySevenCoordinates(coords) {
  const subs=(n,k)=>Array.from({length:1<<n},(_,i)=>i).filter(i=>i.toString(2).replaceAll("0","").length===k);
  const tuples=(n,k)=>{const a=[];const f=(s,x)=>{if(s.length===k){a.push(s);return;}for(let j=x;j<n;j++) f([...s,j],j+1)};f([],0);return a};
  const mask=t=>t.reduce((v,i)=>v|(1<<i),0);
  const baseFaces=tuples(6,3).map(mask), links=tuples(6,2).map(t=>mask([...t,6]));
  const baseQuads=subs(6,4),quads=subs(7,4);
  const score=k=>[4,-1,10,-3,0][k],bit=(n,j)=>Math.floor(n/2**j)%2;
  const baseDigits=baseQuads.map(Q=>baseFaces.flatMap((T,i)=>(T&Q)===T?[i]:[]));
  let hs=0,free=0;const B=2**20-1,L=2**15-1;
  let seed=271828;const next=()=>{seed=Math.imul(1664525,seed)+1013904223>>>0;return seed};
  const samples=[[0,0],[B,L],[B,0],[0,L],...baseFaces.map((_,i)=>[1<<i,0]),...links.map((_,i)=>[0,1<<i])];
  for(let i=0;i<12000;i++)samples.push([next()&B,next()&L]);
  for(const [g,l] of samples){
    const G=new Set([...baseFaces.filter((_,i)=>bit(g,i)),...links.filter((_,i)=>bit(l,i))]);
    const count=Q=>[...G].filter(T=>(T&Q)===T).length;
    const h=B-g, enc6=baseDigits.reduce((z,ls)=>z+score(4-ls.reduce((a,i)=>a+bit(h,i),0)),0);
    const adj=coords.map(([i,a,b,c])=>1-bit(h,i)+bit(l,a)+bit(l,b)+bit(l,c));
    if(enc6!==baseQuads.reduce((z,Q)=>z+score(count(Q)),0))throw Error("base");
    if(enc6+adj.reduce((z,k)=>z+score(k),0)!==quads.reduce((z,Q)=>z+score(count(Q)),0))throw Error("all");
    const clean=quads.every(Q=>count(Q)<4);
    if(clean && !adj.every(q=>q<4))throw Error("eligible");
    hs++;if(clean)free++;
  }
  return {graphsChecked:hs,tetrahedronFree:free,quartetIncidences:hs*35};
}

const coordinates = [[0,0,1,5],[1,0,2,6],[2,0,3,7],[3,0,4,8],[4,1,2,9],[5,1,3,10],[6,1,4,11],[7,2,3,12],[8,2,4,13],[9,3,4,14],[10,5,6,9],[11,5,7,10],[12,5,8,11],[13,6,7,12],[14,6,8,13],[15,7,8,14],[16,9,10,12],[17,9,11,13],[18,10,11,14],[19,12,13,14]];
const result = { four: verifyFourMoments(), seven: verifySevenCoordinates(coordinates) };
console.log(JSON.stringify(result, null, 2));
