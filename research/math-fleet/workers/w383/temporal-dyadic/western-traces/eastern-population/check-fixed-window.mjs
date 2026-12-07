// Every periodic starting row through spatial period 15 is tested directly.
import assert from "node:assert/strict";
const report = {maximumPeriod:15, horizon:96, startingRows:0, siteWindows:0,
  centeredBlack:0, whiteBeforeArrival:0, whiteAfterArrival:0, whiteVacuum:0,
  maxBlackDelayObserved:0, maxWhiteArrivalObserved:0};
function bit(row,j,w) { return (row >>> ((j%w+w)%w))&1; }
for(let w=1; w<=report.maximumPeriod; ++w){
  const mask=(1<<w)-1;
  const tick=row=>(((row<<1)|(row>>>(w-1))) ^ (row|(row>>>1)|((row&1)<<(w-1))))&mask;
  for(let seed=0; seed<=mask; ++seed){
    ++report.startingRows;
    const b=seed&1;
    let m=1;
    while(m<=w && !bit(seed,m,w)) ++m;
    if(m>w) m=Infinity;
    let row=seed;
    const rows=[];
    while(rows.length<report.horizon && (row&1)===b){
      rows.push(row); row=tick(row);
    }
    for(let K=1; K<=6; ++K) for(let L=0; L<=6; ++L){
      for(let t=0; t+L<rows.length; ++t){
        let kind;
        if(b===1 && t>=9*Math.ceil(K/2)) kind="centeredBlack";
        if(!b && !Number.isFinite(m)) kind="whiteVacuum";
        if(!b && Number.isFinite(m) && t<m-Math.max(K,L)) kind="whiteBeforeArrival";
        if(!b && Number.isFinite(m) && t>=m-1+9*Math.floor(K/2)) kind="whiteAfterArrival";
        if(kind===undefined) continue;
        if(kind==="centeredBlack") report.maxBlackDelayObserved=Math.max(report.maxBlackDelayObserved,t);
        if(kind==="whiteAfterArrival") report.maxWhiteArrivalObserved=Math.max(report.maxWhiteArrivalObserved,m);
        ++report[kind]; ++report.siteWindows;
        for(let j=-L; j<=K; ++j) {
          const expected=kind==="whiteBeforeArrival" || kind==="whiteVacuum"
            ? 0 : b ^ (j&1);
          assert.equal(bit(rows[t],j,w),expected,JSON.stringify({w,seed,K,L,t,m,j,kind}));
        }
      }
    }
  }
}
console.log(JSON.stringify(report,null,2));
