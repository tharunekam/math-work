// Exact bounded replay in Q(sqrt(-7)); no floating distance comparisons.
function replay(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const M=2**22;
 let root=0; for(let m=2;m<M;m*=2){if((root*root-root+2)%(2*m)!==0)root+=m;assert((root*root-root+2)%(2*m)===0,"lift")}
 const mod=x=>((x%M)+M)%M;
 const val=x=>{x=mod(x);assert(x!==0,"precision");let k=0;while(x%2===0){x/=2;k++}return k};
 let seed=0x4a65b2c9; const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
 const stat={configurations:0,normChecks:0,terminalEdges:0,matchingChecks:0,terminalLabels:0,twoSplitLabels:0,twoSplitAmbiguousLabels:0,certified:0,newOverPrior:0,oneGradeOnly:0,maxSplitCount:0,failures:0};
 function run(A){
  const n=A.length, E=[], mult=new Map(), levels=new Map();let a0=Infinity,b0=Infinity,D=0,K=0;
  const R=A.map(([a,b])=>[mod(a+b*root),mod(a+b*(1-root))]);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   const a=A[i][0]-A[j][0],b=A[i][1]-A[j][1],d=a*a+a*b+2*b*b;
   const x=val(R[i][0]-R[j][0]),y=val(R[i][1]-R[j][1]);
   assert(x+y===val(d),"norm");E.push([i,j,d,x,y]);a0=Math.min(a0,x);b0=Math.min(b0,y);
   D=Math.max(D,d);K=Math.max(K,x+y);mult.set(d,(mult.get(d)||0)+1);stat.normChecks++;
  }
  K-=a0+b0;
  const labels=new Map(), used=new Set();
  for(let [i,j,d,x,y] of E){
   x-=a0;y-=b0;const k=x+y;
   if(!levels.has(k))levels.set(k,{types:new Set(),max:0});
   const g=levels.get(k);g.types.add(x);g.max=Math.max(g.max,d);
   if(k!==K)continue;
   for(const v of [i,j]){const key=v+","+x;assert(!used.has(key),"terminal matching");used.add(key);stat.matchingChecks++}
   if(!labels.has(d))labels.set(d,{types:new Set(),edges:0});
   const t=labels.get(d);t.types.add(x);t.edges++;stat.terminalEdges++;
  }
  assert(levels.has(0),"unit");
  const unit=levels.get(0).max;assert(mult.get(unit)<=n,"unit rare");
  const old=unit!==D||[...levels].some(([k,t])=>k>0&&t.types.size===1);
  let newCert=false;
  for(const [d,t] of labels){
   stat.terminalLabels++;stat.maxSplitCount=Math.max(stat.maxSplitCount,t.types.size);
   assert(t.edges===mult.get(d),"norm grade label");
   assert(2*t.edges<=n*t.types.size,"edge bound");
   if(t.types.size<=2){
    stat.twoSplitLabels++;assert(mult.get(d)<=n,"rare");
    if(t.types.size===2)stat.twoSplitAmbiguousLabels++;
    if(K>0){assert(d!==unit,"distinct");newCert=true}
   }
  }
  if(K===0)stat.oneGradeOnly++;
  if(newCert){stat.certified++;assert([...mult.values()].filter(c=>c<=n).length>=2,"two rare");if(!old)stat.newOverPrior++}
  stat.configurations++;
 }
 const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);
 for(let mask=0;mask<1<<grid.length;mask++){const A=grid.filter((_,i)=>mask>>i&1);if(A.length>=5&&A.length<=10)run(A)}
 for(let t=0;t<20000;t++){
  const n=5+rand(24),A=[],seen=new Set();
  while(A.length<n){let a=rand(37)-18,b=rand(37)-18;
   if(t%4===1){a*=2;b*=2}if(t%4===2){a*=4;b*=2}if(t%4===3){a=2*a+A.length%2;b=2*b+A.length%2}
   const k=a+","+b;if(!seen.has(k)){seen.add(k);A.push([a,b])}}
  run(A);
 }
 return stat;
}
console.log(JSON.stringify(replay(),null,2));
