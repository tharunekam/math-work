'use strict';
const {pricesForVariance}=require('./raw-variance-assignment');

function verifyRanges(plan,cell,q,le,check) {
  const {first,last,start,stop,goalMillionths,shelves}=plan;
  check([[64,64,2246,4786,1192755],[61,63,2200,5400,1192850],[65,66,2300,5400,1192728],[67,69,2049,5400,1192675]]
    .some(row=>row.join(',')===[first,last,start,stop,goalMillionths].join(',')),'medium domain');
  const goal=q(goalMillionths,1000000),reports=[];
  let next=start,least=q(3);
  for(const shelf of shelves){
    const [left,right]=shelf.energy;
    check(next===left&&left<right&&right<=stop,'continuous shelf coverage');
    const prices=Array.from({length:last-first+1},(_,j)=>pricesForVariance(first+j,left,right));
    const br=prices[0].breaks;
    check(br[0]===0&&br.every((v,i)=>!i||v>br[i-1])
      &&prices.every((v,j)=>v.n===first+j&&v.breaks.join(',')===br.join(',')
        &&v.unit===1000000&&v.qlo===left&&v.qhi===right
        &&v.raw.length===br.length&&v.maxVariance<=br.at(-1)*10000),'all variance duals');
    const top=Math.max(...prices.map(p=>p.maxVariance)),rows=[];
    for(const [a,b,lo,hi,degree] of shelf.cells){
      const i=br.indexOf(lo),j=br.indexOf(hi);
      check(left<=a&&a<b&&b<=right&&i>=0&&i<j&&[10,12,13,14].includes(degree),'cell shape');
      const raw=Math.min(...prices.map(v=>Math.min(...v.raw.slice(i+1,j+1))));
      const lower=cell(first,degree,q(64573663,1000000000),q(a,100000),q(b,100000),
        q(lo,100),q(hi,100),q(raw,1000000)).endpoint;
      check(le(goal,lower),'signed medium lower '+[a,b,lo,hi]);
      if(le(lower,least))least=lower;
      rows.push({energy:[a,b],varianceHundredths:[lo,hi],degree,rawGainMillionths:raw,lower:lower.map(String)});
    }
    const cuts=[...new Set([left,right,...rows.flatMap(r=>r.energy)])].sort((a,b)=>a-b);
    for(let k=0;k+1<cuts.length;k++){
      const windows=rows.filter(r=>r.energy[0]<=cuts[k]&&r.energy[1]>=cuts[k+1])
        .map(r=>r.varianceHundredths).sort((a,b)=>a[0]-b[0]);
      let upto=0;
      for(const [lo,hi] of windows){check(lo<=upto,'gap before variance '+lo);upto=Math.max(hi,upto);}
      check(10000*upto>=top,'uncovered variance at '+cuts[k]);
    }
    reports.push({energy:[left,right],prices,rectangles:rows});next=right;
  }
  check(next===stop,'last energy endpoint');
  return {orders:[first,last],energyScale:100000,interval:[start,stop],leastAdjustedLower:least.map(String),shelves:reports};
}
module.exports={verifyRanges};
