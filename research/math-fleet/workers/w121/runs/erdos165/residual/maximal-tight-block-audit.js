function audit(){
 const pc=x=>{let c=0;for(;x;x&=x-1)c++;return c};
 const subset=(x,y)=>(x&y)===x;
 const out={exhaustive:0,sampled:0,unsplitStrict:0,tightUncrossings:0,partitions:0,sideSelections:0,minimal:0,nonTightComponentMinimal:0,crossingSubfamilies:0,projectedOverlaps:0};
 function test(n,F,kind){
  out[kind]++;let all=(1<<n)-1,A=F.filter(x=>x.length===1),B=F.filter(x=>x.length===2);
  let slack=Array(all+1).fill(0);let valid=true;
  for(let x=1;x<=all;x++){slack[x]=pc(x)-A.filter(t=>subset(t[0],x)).length;if(slack[x]<1)valid=false}
  if(!valid)return;
  out.unsplitStrict++;
  let tight=[];for(let x=1;x<=all;x++)if(slack[x]===1)tight.push(x);
  for(let x of tight)for(let y of tight)if(x&y){out.tightUncrossings++;if(slack[x&y]!==1||slack[x|y]!==1)throw Error("uncrossing")}
  let P=tight.filter(x=>!tight.some(y=>x!==y&&subset(x,y)));
  if(P.reduce((a,b)=>a|b,0)!==all||P.reduce((a,b)=>a+pc(b),0)!==n)throw Error("partition");
  out.partitions++;
  let proj=x=>P.reduce((a,p,i)=>a|((p&x)?1<<i:0),0);
  let C=A.filter(t=>!P.some(p=>subset(t[0],p)));
  let Cq=C.map(t=>[proj(t[0])]),Q=Cq.concat(B.map(t=>t.map(proj)));
  if(Q.length!==P.length-1)throw Error("rank");
  for(let t of Q)if(t.length===2&&(t[0]&t[1]))out.projectedOverlaps++;
  for(let m=1;m<(1<<Cq.length);m++){let u=0;for(let i=0;i<Cq.length;i++)if(m>>i&1)u|=Cq[i][0];out.crossingSubfamilies++;if(pc(u)<pc(m)+2)throw Error("extra surplus")}
  // Original direct proper-subset active-blocker condition.
  let direct=true;
  for(let x=0;x<all;x++){
   let act=F.filter(t=>t.every(s=>(s&x)!==0)).length;
   if(act<pc(x)){direct=false;break}
  }
  // Quotient explicit simultaneous side-selection recursion.
  function visit(i,u,k){
   if(i===Q.length){out.sideSelections++;return k===0||pc(u)>=k+1}
   let ok=visit(i+1,u,k);
   for(let s of Q[i]){let z=visit(i+1,u|s,k+1);ok=ok&&z}
   return ok
  }
  let contracted=visit(0,0,0);if(direct!==contracted)throw Error("quotient equivalence "+JSON.stringify({n,F,P,Q,direct,contracted}));
  if(direct){out.minimal++;
   let comps=Array.from({length:n},(_,i)=>1<<i);
   for(let [s] of A){let hit=comps.filter(c=>c&s);comps=comps.filter(c=>!(c&s));comps.push(hit.reduce((a,b)=>a|b,0))}
   if(comps.some(c=>slack[c]!==1))out.nonTightComponentMinimal++;
  }
 }
 function options(n){let a=(1<<n)-1,F=[];for(let x=1;x<=a;x++){F.push([x]);for(let y=x+1;y<=a;y++)if(!(x&y))F.push([x,y])}return F}
 for(let n=1;n<=4;n++){let O=options(n);function rec(F,start){if(F.length===n-1){test(n,F,"exhaustive");return}for(let i=start;i<O.length;i++)rec(F.concat([O[i]]),i)}rec([],0)}
 let seed=172903;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 for(let n=5;n<=8;n++){let O=options(n);for(let i=0;i<2000;i++)test(n,Array.from({length:n-1},()=>O[rnd(O.length)]),"sampled")}
 test(4,[[3],[14],[5,10]],"sampled");out.passed=true;return out
}
console.log(JSON.stringify(audit(), null, 2));
