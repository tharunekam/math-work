import {oddLayouts, solveAnchoredProfile, solveOddSpecial} from "./replay-one-pair-at-51.mjs";
const lib={oddLayouts,solveAnchoredProfile,solveOddSpecial};

function boundedExceptional67(side, maxCount, visit) {
  const ks = Array.from({length:33}, (_,i)=>i+1).filter(k=>k!==17 && 2*k<=side);
  const target = (side*side-1717)/2, mid = Math.floor(ks.length/2);
  function half(chunk, use) {
    const size=2**chunk.length, sums=new Int32Array(size), counts=new Uint8Array(size);
    for(let mask=0;mask<size;mask++) {
      if(mask){const bit=mask&-mask, i=31-Math.clz32(bit); sums[mask]=sums[mask^bit]+chunk[i]**2; counts[mask]=counts[mask^bit]+1}
      if(sums[mask]<=target&&counts[mask]<=maxCount) use(sums[mask],counts[mask],mask);
    }
  }
  const lower=ks.slice(0,mid),upper=ks.slice(mid),buckets=new Map();
  half(upper,(sum,count,mask)=>{if(!buckets.has(sum))buckets.set(sum,[]);buckets.get(sum).push([mask,count])});
  let index=0;half(lower,(sum,count,mask)=>{
    for(const [top,n] of buckets.get(target-sum)??[])if(count+n<=maxCount){
      const chosen=[];for(let i=0;i<lower.length;i++)if(mask&(1<<i))chosen.push(lower[i]);
      for(let i=0;i<upper.length;i++)if(top&(1<<i))chosen.push(upper[i]);
      visit(chosen,index++);
    }
  });
  return index;
}

function siftExceptional(lib, ks, side, steps) {
  const set = new Set(ks);
  const counts = {raw:0, norm:0};
  for (const [method,budget] of steps) {
    if (method === "raw") {
      const r = lib.solveOddSpecial(ks,17,2*side,side,budget);
      counts.raw += r.nodes;
      if (r.solution) return {kind:"positive",placement:r.solution,counts};
      if (!r.capped) return {kind:"excluded",at:method+budget,counts};
    } else {
      for (const form of [0,1]) {
        const t=lib.oddLayouts(17,form);
        const parts = t.cells.filter(([tag])=>set.has(-tag)).concat(t.special);
        parts.sort((a,b)=>b[1]*b[2]-a[1]*a[2]||a[0]-b[0]);
        const r=lib.solveAnchoredProfile(parts,side,{budget,cache:Math.min(budget,65000)});
        counts.norm += r.nodes;
        if (!r.capped&&!r.solution) return {kind:"excluded",at:method+budget,counts};
      }
    }
  }
  return {kind:"open",counts};
}

const side=Number(process.argv[2]);
if (![87,103,105,111].includes(side)) throw Error("Expected exceptional side 87, 103, 105, or 111");
const first=Number(process.argv[3] ?? 0), last=Number(process.argv[4] ?? Infinity);
if (!Number.isInteger(first) || first<0 || last<first || !(last===Infinity || Number.isInteger(last))) throw Error("Invalid inventory interval");
const steps=side===111?[["norm",350],["norm",3500],["raw",7000]]:[["norm",350],["norm",2000]];
const report={side, first, processed:0, nodes:{raw:0,norm:0}, methods:{}, open:[], positive:[]};
const total=boundedExceptional67(side,10,(ks,index)=>{
  if(index<first || index>=last)return;
  report.processed++;
  const result=siftExceptional(lib,ks,side,steps);
  report.nodes.raw+=result.counts.raw;report.nodes.norm+=result.counts.norm;
  if(result.kind==="excluded") report.methods[result.at]=(report.methods[result.at]??0)+1;
  else if(result.kind==="open") report.open.push({index,ks});
  else report.positive.push({index,ks,tiles:result.placement});
});
console.log(JSON.stringify({...report,total},null,2));
