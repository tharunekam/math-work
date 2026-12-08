// Exact integer regression for PairFreePrimitiveThirdMoment.md
function regression(){
 const assert=(v,msg)=>{if(!v)throw new Error(msg)};
 let counts={rows:0,plusRows:0,ordinaryRows:0,pairSupports:0,disjointTriplePairs:0,singletons:0,midpointExceptions:0,matchingOrders:0,prefixQuotas:0,correctedMoments:0,doubledDonors:0,donorTriples:0,quadraticPairSupports:0};
 let seed=0x3c6ef372;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 const intersect=(a,b)=>a.filter(x=>b.includes(x));
 function inspect(A,expectedPlus=false,expectedPairMin=0){
  counts.rows++; const n=A.length;
  let pairs=new Map(),triples=new Map(),p4=0,p3=0,g3=n, E2=0,E3=0,W3=0,edges=new Map();
  function add(M,s,z){if(!M.has(s))M.set(s,[]);M.get(s).push(z)}
  for(let i=0;i<n;i++)for(let j=i;j<n;j++){
   add(pairs,A[i]+A[j],{v:[...new Set([i,j])],w:i===j?1:2});
   for(let k=j;k<n;k++) add(triples,A[i]+A[j]+A[k],{v:[...new Set([i,j,k])],w:i===k?1:(i===j||j===k?3:6)});
  }
  for(let L of pairs.values()){
   let w=L.reduce((s,x)=>s+x.w,0);E2+=w*w;
   for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++){
    assert(intersect(L[i].v,L[j].v).length===0,"nonprimitive pair");
    const v=[...L[i].v,...L[j].v].sort((a,b)=>a-b);
    if(v.length===3){p3++;g3+=2;}else {assert(v.length===4,"pair length");p4++;}
    edges.set(v.join(","),v);
   }
  }
  for(let L of triples.values()){
   let w=L.reduce((s,x)=>s+x.w,0);E3+=w*w;
   for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++) if(!intersect(L[i].v,L[j].v).length)W3+=2*L[i].w*L[j].w;
  }
  counts.disjointTriplePairs+=W3; counts.correctedMoments++;
  assert(W3===E3-(6*n**3-9*n*n+4*n)-9*(n-2)*(E2-(2*n*n-n))-6*(g3-n),"corrected moment");
  if(expectedPlus)assert(W3===0,"planted plus");
  if(W3!==0)return;
  counts.plusRows++; let E=[...edges.values()]; counts.pairSupports+=E.length;
  if(!E.length)counts.ordinaryRows++;
  assert(E.length>=expectedPairMin,"quadratic pair supports");
  if(expectedPairMin)counts.quadraticPairSupports+=E.length;
  for(let i=0;i<E.length;i++)for(let j=i+1;j<E.length;j++){
   let I=intersect(E[i],E[j]);if(I.length===1){
    counts.singletons++;
    assert(E[i].length===3&&E[j].length===3&&E[i][1]===I[0]&&E[j][1]===I[0],"singleton");
    counts.midpointExceptions++;
   }
  }
  for(let trial=0;trial<4;trial++){
   let order=E.slice();if(trial===1)order.reverse();else if(trial>=2)for(let i=order.length-1;i>0;i--){let j=rand()%(i+1);[order[i],order[j]]=[order[j],order[i]]}
   let used=new Set(),keep=new Set();
   for(let e of order)if(!e.some(x=>used.has(x))){for(let x of e)used.add(x);keep.add(e[0]);}
   for(let i=0;i<n;i++)if(!used.has(i))keep.add(i);
   for(let e of E)assert(!e.every(x=>keep.has(x)),"surviving pair");
   let total=0;
   for(let i=0;i<n;i++){if(keep.has(i))total++;assert(4*total>=i+1,"prefix quota");counts.prefixQuotas++;}
   let all=new Set(),B=A.filter((_,i)=>keep.has(i));
   for(let i=0;i<B.length;i++)for(let j=i;j<B.length;j++)for(let k=j;k<B.length;k++){
    let s=B[i]+B[j]+B[k];assert(!all.has(s),"retained ordinary B3");all.add(s);
   }
   counts.matchingOrders++;
  }
 }
 for(let mask=0;mask<(1<<13);mask++)inspect(Array.from({length:13},(_,i)=>i).filter(i=>mask&(1<<i)));
 for(let j=0;j<500;j++){let A=[...new Set(Array.from({length:4+rand()%12},()=>rand()%91))].sort((a,b)=>a-b);inspect(A);}
 // Two symmetric arithmetic progressions about one center. Exact checks also establish plus.
 for(let p=1;p<=7;p++)for(let q=10*p;q<=12*p;q+=p)inspect([0,q-p,q,q+p,2*q],true);
 for(let p of [5,7,11,13,17,19,23,29,31]){
  const base=3*p, P=Array.from({length:p},(_,i)=>i+base*(i*i%p)+base*base*(i*i*i%p)).sort((a,b)=>a-b);
  let sums=new Set();for(let i=0;i<p;i++)for(let j=i;j<p;j++)for(let k=j;k<p;k++){let s=P[i]+P[j]+P[k];assert(!sums.has(s),"donor B3");sums.add(s);counts.donorTriples++;}
  const A=P.flatMap(x=>[4*x,4*x+1]);inspect(A,true,p*(p-1)/2);counts.doubledDonors++;
 }
 return counts;
}
console.log(JSON.stringify(regression()));
