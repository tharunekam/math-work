'use strict';
function replay(){
 const R=[[7,11,13,14,19,21,22,25,26,28],[7,11,13,14,19,21,22,25,26,35,67,131],[7,11,13,14,19,21,22,25,35,37,67,69,131,133],[7,11,13,14,19,21,22,35,37,38,67,69,70,131,133,134],[7,11,13,14,19,21,25,35,37,41,67,69,73,131,133,137],[7,11,13,14,19,21,26,28,38,41],[7,11,13,14,19,21,26,35,38,41,67,131],[7,11,13,14,19,28,37,42,70,73],[7,11,13,19,21,25,35,37,41,49,67,69,73,81,97,131,133,137,145,161,193],[7,11,13,19,21,26,28,38,41,49],[7,11,13,19,21,26,35,38,41,49,67,131],[7,11,13,19,22,28,37,38,42,49],[7,11,13,22,26,28,38,42,44,49],[7,11,21,26,28,38,41,44,49,50],[7,25,42,52,76,82,97]];
 const C=[[3,[1,1,1,1,1,0,0,0]],[4,[2,2,1,1,1,0,0,0]],[5,[3,2,2,1,1,0,0,0]],[2,[1,1,1,0,0,0,0,0]],[3,[2,1,1,1,0,0,0,0]],[2,[1,1,1,1,0,0,0,0]],[2,[1,1,1,1,0,0,0,0]],[2,[1,1,1,1,0,0,0,0]],[1,[1,0,0,0,0,0,0,0]],[3,[1,1,1,1,1,1,0,0]],[1,[1,1,0,0,0,0,0,0]],[3,[1,1,1,1,1,1,0,0]],[3,[1,1,1,1,1,1,0,0]],[3,[1,1,1,1,1,1,0,0]]];
 const Y={5:[0,-1,-1,-1,-1,2,2,-2,-2],6:[-2,2,2,-3,-3,3,3,-2,-2],7:[-6,1,1,1,1,4,4,4,-6],10:[-1,-1,-1,1,1,1,1,-1,0]};
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const pc=m=>{let c=0;while(m){m&=m-1;c++}return c};
 const masks=Array.from({length:256},(_,i)=>i);
 const T=masks.filter(m=>pc(m)===3),Q=masks.filter(m=>pc(m)===4);
 const key=f=>[...f].sort((a,b)=>a-b).join(",");
 const maximal=new Set(); let bkCalls=0;
 function bk(f,P,X){bkCalls++;if(!P.length&&!X.length){maximal.add(key(f));return}
  let u=[...P,...X].reduce((a,b)=>P.filter(v=>v!==b&&(v&b)).length>P.filter(v=>v!==a&&(v&a)).length?b:a,0);
  for(const v of P.filter(v=>v===u||!(v&u))){bk([...f,v],P.filter(w=>w!==v&&(w&v)),X.filter(w=>w!==v&&(w&v)));P=P.filter(w=>w!==v);X=[...X,v]}
 }
 bk([],T,[]);assert(maximal.size===23936,"maximal count");
 const remaining=new Set(maximal),orbits=[];
 for(const f of R){assert(remaining.has(key(f)),"distinct orbit");const orbit=new Set();
  function perm(p,unused){if(!unused.length){orbit.add(key(f.map(m=>p.reduce((a,v,i)=>a+((m>>i&1)<<v),0))));return}for(const i of unused)perm([...p,i],unused.filter(j=>j!==i))}
  perm([],Array.from({length:8},(_,i)=>i));
  for(const s of orbit){assert(remaining.delete(s),"orbit member")}orbits.push(orbit.size);
 }
 assert(remaining.size===0,"complete orbits");
 const val=(m,w)=>w.reduce((a,v,i)=>a+((m>>i&1)?v:0),0);
 let coverChecks=0,strict=0,noQuad=0,separatorCases=0,separatorChecks=0;
 for(let n=0;n<C.length;n++){const [d,w]=C[n],W=w.reduce((a,b)=>a+b,0);
  assert(W<=2*d&&w.every(v=>v>=0),"cover budget");
  for(const m of R[n]){assert(val(m,w)>=d,"cover constraint");coverChecks++}
  if(W<2*d){strict++;continue}
  const triples=R[n].filter(m=>val(m,w)===d),quads=Q.filter(m=>val(m,w)===0);
  if(!quads.length){noQuad++;continue}
  const y=Y[n];assert(y&&5*y[0]+2*y.slice(1).reduce((a,b)=>a+b,0)<0,"negative separator");
  for(const u of quads){separatorCases++;for(const m of [...triples,...quads].filter(m=>m&u)){assert(y[0]+val(m,y.slice(1))>=0,"nonnegative column");separatorChecks++}}
 }
 assert(R[14].every(m=>!(m&128)),"spare coordinate");
 const m=[308,394,196,7,82,105,145],mult=[2,2,1,1,1,2,1];let templateChecks=0;
 for(const a of m)for(const b of m){assert(a&b,"nine intersect");templateChecks++}
 assert(mult.reduce((a,b)=>a+b,0)===10,"nine labels");
 for(let i=0;i<9;i++)assert(m.reduce((a,v,j)=>a+((v>>i&1)?mult[j]:0),0)===4,"nine degrees");
 return {maximalFamilies:maximal.size,bkCalls,orbits,coverChecks,strictCoverOrbits:strict,noQuadOrbits:noQuad,separatorCases,separatorChecks,templateChecks,scope:"Exact t_min(10a,6a,2)=9; t_min(q,r,2)>=9 for q<=5r/3, q>=r+3. Restricted all-distinct repair model only."};
}
console.log(JSON.stringify(replay(),null,2));
