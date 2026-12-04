// Exact integer coefficient replay for two C5-neighborhood half certificates.
// Returned rational constants use [numerator,denominator] pairs; verification remains mathematical, not Lean.
const edges=[[0,3],[0,4],[0,5],[0,8],[0,11],[1,4],[1,5],[1,6],[1,8],[1,11],[2,5],[2,6],[2,7],[2,8],[2,11],[3,6],[3,7],[3,9],[3,12],[4,7],[4,9],[4,12],[5,9],[5,12],[6,10],[6,13],[7,10],[7,13],[8,9],[8,13],[8,14],[9,10],[9,15],[10,11],[10,14],[11,12],[11,15],[12,13],[12,14],[13,15],[14,15]];
const A=Array.from({length:16},()=>Array(16).fill(false));
for(const [x,y] of edges)A[x][y]=A[y][x]=true;
const V=Array.from({length:16},(_,i)=>i),C=[0,1,2,3,4];
const K=C.flatMap(i=>[false,true].map(b=>({i,b,full:[i,(i+2)%5],pivot:(i+(b?4:3))%5,endpoint:(i+(b?0:2))%5})));
function assert(x,m){if(!x)throw Error(m);}
const hist=()=>C.map(()=>0n),one=x=>x?1n:0n;
const patternRows=[];
for(const q of [-1,...C]){
 const selected=K.filter(k=>!k.full.includes(q)),hits=selected.filter(k=>k.pivot===q);
 const end=hist(),piv=hist(),full=hist(),massSlack=hist(),net=hist();
 for(const k of selected){end[k.endpoint]++;for(const j of k.full)full[j]++;}
 for(const k of hits)piv[k.i]++;
 for(const j of C){
  // y_g=1/5-e+t_(g+1)+t_(g+2).
  massSlack[j]=end[(j+4)%5]+end[(j+3)%5];
  net[j]=massSlack[j]-piv[j];
 }
 if(q<0){assert(selected.length===10&&hits.length===0,"empty cardinalities");assert(end.every(x=>x===2n),"empty endpoints");assert(full.every(x=>x===4n),"empty full counts");}
 else{
  assert(selected.length===6&&hits.length===2,"singleton cardinalities");
  const cyclic=arr=>C.map(j=>arr[(q+j)%5]);
  assert(cyclic(end).every((x,j)=>x===[0n,2n,1n,1n,2n][j]),"singleton endpoints");
  assert(cyclic(net).every((x,j)=>x===[3n,1n,1n,3n,2n][j]),"singleton net costs");
  assert(cyclic(full).every((x,j)=>x===[0n,4n,2n,2n,4n][j]),"singleton full counts");
  assert(net.every(x=>x>=1n),"net slack price lower");
 }
 patternRows.push({q,selected:selected.length,pivotHits:hits.length,endpointMultiplicities:end,pivotPairCounts:piv,fullMembershipCounts:full,slackMultiplicity:massSlack,netSlackMultiplicity:net});
}
let cycles=0,classifiedBad=0,badGoodEdges=0,maxSingleCount=0,maxEmptyCount=0;
for(const v0 of V)for(const v1 of V)if(v1>v0&&A[v0][v1])
for(const v2 of V)if(v2>v0&&v2!==v1&&A[v1][v2])
for(const v3 of V)if(v3>v0&&v3!==v1&&v3!==v2&&A[v2][v3])
for(const v4 of V)if(v4>v1&&v4!==v2&&v4!==v3&&A[v3][v4]&&A[v4][v0]){
 const cyc=[v0,v1,v2,v3,v4],twinClass=V.map(v=>C.find(j=>A[v][cyc[(j+1)%5]]&&A[v][cyc[(j+4)%5]])??-1);
 for(const v of V)if(twinClass[v]===-1){
  const ns=C.filter(j=>A[v][cyc[j]]);assert(ns.length<=1,"bad vertex has at most one literal neighbor");
  const q=ns.length?ns[0]:-1;classifiedBad++;
  for(const u of V)if(twinClass[u]>=0&&!cyc.includes(u)&&A[v][u]){
   const g=twinClass[u],count=K.filter(k=>!k.full.includes(q)&&k.full.includes(g)).length;
   if(q<0){assert(count<=4,"empty bad/full-twin count");maxEmptyCount=Math.max(maxEmptyCount,count);}
   else{
    assert(g!==(q+1)%5&&g!==(q+4)%5,"forbidden common literal neighbor");
    assert(count<=2,"single bad/full-twin count");maxSingleCount=Math.max(maxSingleCount,count);
   }
   badGoodEdges++;
  }
 }
 cycles++;
}
assert(cycles===158,"literal C5 enumeration");
const result={
 choices:10,patternRows,vega:{cycles,classifiedBad,badGoodEdges,maxSingleCount,maxEmptyCount},
 baseMean:{constant:[1,25],e:[3,25],sumSlackSquared:[-1,5]},
 baseUpper:{constant:[1,25],e:[3,25],eSquared:[-4,25]},
 baselineAndPivotBadSingleton:{constant:[-1,5],e:[4,5]},
 baselineAndPivotBadEmpty:{constant:[-2,5],e:[2,5]},
 coarseCorrectionSingleton:{constant:[-1,5],e:[7,5],tau:[6,5]},
 coarseCorrectionEmpty:{constant:[-2,5],e:[7,5],tau:[2,1]},
 pooledCorrectionSingleton:{constant:[-1,5],e:[7,5],tau:[2,5]},
 pooledCorrectionEmpty:{constant:[-2,5],e:[7,5],tau:[4,5]},
 uniformCoarse:{condition:"31e+30tau<=2",requiredExtraFeasibility:false,energy:"1/25+e*(31e+30tau-2)/25"},
 pooled:{condition:"31e+10tau<=2 and e+max_class_twin_mass<=1/10",energy:"1/25+e*(31e+10tau-2)/25"},
 check:"exact incidence and coefficient replay only; unrestricted H1 not solved"
};
return JSON.parse(JSON.stringify(result,(_,v)=>typeof v==="bigint"?v.toString():v));