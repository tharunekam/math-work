// Rebuild quadratic Bose rulers and replay every change of cyclic generator
// and every non-base shift. Run with node verify_bose_covered_spacing.mjs.
function replay() {
  function add(a,b,p,c) {
    let out=0,place=1;
    while(a||b) {
      out+=((a%p+c*(b%p))%p+p)%p*place;
      a=Math.floor(a/p); b=Math.floor(b/p); place*=p;
    }
    return out;
  }
  function primitiveField(p,e) {
    const size=p**e;
    for(let low=1;low<size;low++) {
      if(low%p===0)continue;
      const logs=new Int32Array(size).fill(-1),power=[];
      let x=1;
      while(x && logs[x]===-1){
        logs[x]=power.length;power.push(x);
        const t=p*x; x=add(t%size,low,p,-Math.floor(t/size));
      }
      if(x===1 && power.length===size-1)return {low,logs,power};
    }
    throw Error("primitive polynomial");
  }
  function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
  const orders=[[2,1],[3,1],[2,2],[5,1],[7,1],[2,3],[3,2],[11,1],[13,1],[2,4],
    [17,1],[19,1],[23,1],[5,2],[3,3],[29,1],[31,1],[2,5],[7,2],[2,6]];
  const rows=[];
  let croppedRulers=0,checkedShortDistances=0,excludedSpecialDistance=0,q3Witness=null;
  let generators=0,checkedDifferences=0,checkedShortArcs=0,nonbaseShifts=0,shiftedLinePoints=0,generatorShiftPairs=0;
  for(const [p,e] of orders) {
    const q=p**e,M=q*q-1,{low,logs,power}=primitiveField(p,2*e);
    const field=[0,...Array.from({length:q-1},(_,i)=>power[(q+1)*i])];
    const first=field.map(a=>logs[add(p,a,p,1)]);
    if(new Set(first).size!==q || first.includes(-1))throw Error("shifted field line");
    // The non-base shifts are beta*X+c with beta in Fq*, c in Fq.
    // Their logarithm sets are translates of the same representative line.
    const thetaSeen=new Set(), base=new Set(field);
    for (const beta of field.slice(1)) {
      const logBeta=logs[beta], betaX=power[(logBeta+logs[p])%M];
      const translated=new Set(first.map(x=>(x+logBeta)%M));
      for(const c of field) {
        const theta=add(betaX,c,p,1);
        if(base.has(theta)||thetaSeen.has(theta)) throw Error("quadratic basis");
        thetaSeen.add(theta);
        for(const a of field) {
          if(!translated.has(logs[add(theta,a,p,1)]))throw Error("non-base shifted line");
          shiftedLinePoints++;
        }
      }
    }
    if(thetaSeen.size!==q*q-q)throw Error("quadratic coverage");
    nonbaseShifts+=thetaSeen.size;
    let count=0,minGap=Infinity;
    for(let u=1;u<M;u++){
      if(gcd(u,M)!==1)continue;
      generators++;count++;
      const a=first.map(n=>u*n%M).sort((x,y)=>x-y);
      const gap=a.map((x,i)=>(a[(i+1)%q]-x+M)%M),G=Math.max(...gap);
      minGap=Math.min(minGap,G);
      if(q>2){
        const t=(a[gap.indexOf(G)]+1)%M, L=2*(q-1);
        const B=a.map(x=>(x-t+M)%M-L+1).sort((x,y)=>x-y);
        if(B[0]<1 || B.at(-1)>(q-1)**2 || new Set(B).size!==q)throw Error("crop endpoints");
        const count=new Map();
        for(let j=0;j<B.length;j++)for(let i=0;i<j;i++) {
          const d=B[j]-B[i]; if(count.has(d))throw Error("repeated integer distance");
          count.set(d,B[i]);
        }
        for(let d=1;d<=L;d++){
          if(count.has(d)!==(d!==q+1))throw Error("wrong short positive spectrum");
          if(d===q+1)excludedSpecialDistance++;else checkedShortDistances++;
        }
        if(q===3 && q3Witness===null){
          q3Witness={marks:B,positiveDistances:[...count.keys()].sort((a,b)=>a-b),absent:4};
        }
        croppedRulers++;
      }
      generatorShiftPairs+=thetaSeen.size;
      if(q>2 && G<2*q-1)throw Error("empty-window neighboring gap");
      if(q===2 && G>=2*q-1)throw Error("q=2 sharpness");
      if(q>2 && 15001*M>=10000*q*G)throw Error("normalized gap");
      if(q===2 && 15001*M<10000*q*G)throw Error("q=2 negative control");
      const seen=new Uint8Array(M);
      for(let i=0;i<q;i++)for(let j=0;j<q;j++)if(i!==j){
        checkedDifferences++;
        const d=(a[j]-a[i]+M)%M;
        if(++seen[d]!==1 || d%(q+1)===0)throw Error("excluded subgroup");
        if(d<=Math.floor(q/2)){
          checkedShortArcs++;
          const b=(j+q-1)%q;
          if(a[(b+1)%q]!==((a[i]+d)%M) || gap[i]>d || gap[b]>d)throw Error("ordered representative");
        }
      }
      for(let d=0;d<M;d++)if(seen[d]!==Number(d%(q+1)!==0))throw Error("coverage");
    }
    rows.push({q,primitivePolynomialLow:low,generators:count,minimumLargestGap:minGap});
  }
  return {orders:orders.length,croppedRulers,checkedShortDistances,excludedSpecialDistance,q3Witness,generators,nonbaseShifts,generatorShiftPairs,shiftedLinePoints,checkedDifferences,checkedShortArcs,rows};
}

console.log(JSON.stringify(replay(),null,2));
