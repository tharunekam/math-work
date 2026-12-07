function audit(cases,limit) {
 const primes=[2,3,5,7,11,13,17,19,23,29,31], rows=[];
 const count=mask=>{let n=0;for(;mask;mask&=mask-1n)++n;return n;};
 for(const [u,x] of cases) {
   const old=primes.filter(p=>p<=u), fresh=primes.filter(p=>p>u&&p<=x);
   const phaseHeights=[];
   const Q=old.reduce((a,p)=>a*p,1), hist={}, witnesses={}; let visits=0;
   for(let b=0;b<Math.min(Q,limit);b++){
     function check(H){
       const S=[];for(let n=1;n<=H;n++)if(old.every(p=>(n+b)%p))S.push(n);
       const R=fresh.map(p=>{const ws=Array(p).fill(0n); S.forEach((n,i)=>ws[n%p]|=1n<<BigInt(i)); return ws.filter(m=>count(m)>1);});
       const memo=new Map();
       function recur(i,m,remain){
         ++visits; const n=count(m);
         if(n<=remain)return true;
         if(i>=R.length)return false;
         const key=i+","+m+","+remain;
         if(memo.has(key))return memo.get(key);
         let top=0;
         for(let j=i;j<R.length;j++) {
           let save=0;for(const row of R[j])save=Math.max(save,count(row&m)-1);
           top+=save;
         }
         if(top<n-remain){memo.set(key,false);return false;}
         const choices=R[i].map(row=>row&m).filter(row=>count(row)>1).sort((a,b)=>count(b)-count(a));
         // Using a multirow class can safely claim all of its as-yet uncovered sites.
         // Otherwise reserve the row for one final singleton, retaining its budget.
         const yes=choices.some(row=>recur(i+1,m&~row,remain-1))||recur(i+1,m,remain);
         memo.set(key,yes);return yes;
       }
       return recur(0,(1n<<BigInt(S.length))-1n,R.length);
     }
     let lo=0,hi=8;while(check(hi)){lo=hi;hi*=2;}
     while(hi>lo+1){const mid=Math.floor((hi+lo)/2);if(check(mid))lo=mid;else hi=mid;}
     if(!check(lo)||check(lo+1))throw Error("height boundary");
     phaseHeights.push(lo);
     hist[lo]=(hist[lo]||0)+1;witnesses[lo]??=b;
   }
   const values=Object.keys(hist).map(Number);
   rows.push({u,x,period:Q,phases:Math.min(Q,limit),min:Math.min(...values),max:Math.max(...values),hist,witnesses,visits,phaseHeights});
 }
 return rows;
}

function wheelCensus() {
  const primes=[2,3,5,7,11,13,17,19,23], cuts=[5,7,11,13], Q=30030;
  const P=primes.reduce((a,p)=>a*p,1), fullest=new Uint8Array(Q);
  const step=1<<20;
  let prev=-1,units=0,globalMax=0;
  for (let lo=1;lo<=P+1;lo+=step) {
    const hi=Math.min(P+2,lo+step), block=new Uint8Array(hi-lo);
    for(const p of primes)
      for(let i=(p-lo%p)%p;i<block.length;i+=p)block[i]=1;
    for(let j=0;j<block.length;j++)if(!block[j]) {
      const n=lo+j,gap=n-prev-1;globalMax=Math.max(globalMax,gap);
      let idx=(prev%Q+Q)%Q;
      for(let d=gap;d>0;d--){if(d>fullest[idx])fullest[idx]=d;if(++idx===Q)idx=0;}
      ++units;prev=n;
    }
  }
  if(prev!==P+1||units-1!==primes.reduce((u,p)=>u*(p-1),1)) throw Error("period");
  const rows=cuts.map(u=>{const mod=primes.filter(p=>p<=u).reduce((a,p)=>a*p,1), cs=new Uint8Array(mod);
    for(let j=0;j<Q;j++)cs[j%mod]=Math.max(cs[j%mod],fullest[j]);
    const hist={};for(const h of cs)hist[h]=(hist[h]||0)+1;
    return {u,mod,hist,phaseHeights:Array.from(cs)};});
  return {P,units:units-1,globalMax,rows};
}
function report(){
  const cuts=[5,7,11,13], all=audit(cuts.flatMap(u=>[23,29,31].map(x=>[u,x])),30030);
  const segmented=wheelCensus();
  for(const row of segmented.rows){
    const paired=all.find(a=>a.u===row.u && a.x===23);
    if(row.phaseHeights.some((n,i)=>n!==paired.phaseHeights[i]))throw Error("phase mismatch at "+row.u);
  }
  const envelope=[];
  for(const x of [23,29,31])for(let j=0;j<cuts.length-1;j++){
    const u=cuts[j],v=cuts[j+1],parent=all.find(a=>a.u===u&&a.x===x),child=all.find(a=>a.u===v&&a.x===x);
    const best=Array(parent.period).fill(-1),ties=Array(parent.period).fill(0);
    for(let b=0;b<child.period;b++){
      const a=b%parent.period,h=child.phaseHeights[b];
      if(h>parent.phaseHeights[a])throw Error("later optimum exceeds earlier optimum");
      if(h>best[a]){best[a]=h;ties[a]=1;}else if(h===best[a])++ties[a];
    }
    for(let a=0;a<parent.period;a++)if(parent.phaseHeights[a]!==best[a])throw Error("unattained envelope");
    envelope.push({u,v,x,parents:parent.period,children:child.period,minimumMaximizers:Math.min(...ties),maximumMaximizers:Math.max(...ties),uniquelyAttained:ties.filter(h=>h===1).length});
  }
  const allDigest=all.map(r=>({u:r.u,x:r.x,sum:r.phaseHeights.reduce((a,v)=>a+v,0)}));
  for(const row of [...all,...segmented.rows])delete row.phaseHeights;
  return {envelope,cases:all.reduce((a,row)=>a+row.phases,0),phaseByPhaseSegmentedComparisons:segmented.rows.reduce((a,row)=>a+row.mod,0),
    maskedAssignmentRecursions:all.reduce((a,row)=>a+row.visits,0),completeWheel:segmented,allDigest,results:all};
}
console.log(JSON.stringify(report(),null,2));
