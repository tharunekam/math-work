function patterns(n) {
  const out=[[]];
  for (let i=0;i<n;i++) {
    out.push([i]);
    for (let j=0;j<i;j++) out.push([j,i]);
  }
  return out;
}

function schedule(count,h) {
  if (count.some(x=>x<0||x>h)||count.reduce((a,b)=>a+b,0)>2*h) return null;
  const bins=Array.from({length:h},()=>[]);
  let cursor=0;
  count.forEach((x,i)=>{
    for (let j=0;j<x;j++) bins[cursor++%h].push(i);
  });
  if(bins.some(b=>b.length>2||new Set(b).size!==b.length)) throw Error('invalid pair scheduling');
  return bins;
}

function enumerate(n,h) {
  const basis=patterns(n);
  let seen=new Set([Array(n).fill(0).join(',')]);
  for(let k=0;k<h;k++) {
    const next=new Set();
    for(const str of seen) {
      const r=str.split(',').map(Number);
      for(const subset of basis) {
        const v=r.slice();
        for(const i of subset) v[i]++;
        next.add(v.join(','));
      }
    }
    seen=next;
  }
  return seen;
}

function triples(xs) {
  const sums=new Set();
  for(let i=0;i<xs.length;i++) for(let j=0;j<=i;j++) for(let k=0;k<=j;k++)
    sums.add(xs[i]+xs[j]+xs[k]);
  return sums.size;
}

function main() {
  const histograms=[];
  for(let n=1;n<=5;n++) for(let h=1;h<=5;h++) {
    const got=enumerate(n,h);
    let feasible=0, tested=0, best=0;
    for(let encoding=0;encoding<(h+1)**n;encoding++) {
      let x=encoding;
      const count=Array.from({length:n},()=>{
        const digit=x%(h+1);x=Math.floor(x/(h+1));return digit;
      });
      const allocation=schedule(count,h);
      if(Boolean(allocation)!==got.has(count.join(','))) throw Error('histogram mismatch');
      if(allocation) {
        const back=Array(n).fill(0);
        for(const pair of allocation) for(const i of pair) back[i]++;
        if(back.join(',')!==count.join(',')) throw Error('allocation mismatch');
        feasible++;
        best=Math.max(best,Math.min(...count.map((a,i)=>(i+1)*a)));
      }
      tested++;
    }
    const can=t=>{
      const c=Array.from({length:n},(_,i)=>Math.ceil(t/(i+1)));
      return c.every(x=>x<=h)&&c.reduce((a,b)=>a+b,0)<=2*h;
    };
    if(!can(best)||can(best+1)) throw Error('integer minimax mismatch');
    histograms.push({n,h,tested,feasible,weightedOptimum:best});
  }

  const sites=[1n,8n,27n,64n,125n], anchors=sites.slice(), weights=[1,2,3,4,5];
  if(triples(sites)!==35)throw Error('seed B3');
  const witnessCounts=[120,60,40,30,24],width=137;
  const bins=schedule(witnessCounts,width);
  const seedHigh=4n*sites.at(-1)+1n; sites.push(seedHigh);
  const labels=[];
  for(const b of bins) {
    const h=4n*sites.at(-1)+1n;
    if(h<=3n*sites.at(-1)) throw Error('separation certificate');
    sites.push(h);
    const u=b.length?anchors[b[0]]:seedHigh;
    const v=b.length===2?anchors[b[1]]:u;
    labels.push(h-u-v);
  }
  const ds=new Set();
  for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++)ds.add(sites[i]-sites[j]);
  if(ds.size!==sites.length*(sites.length-1)/2||new Set(labels).size!==width)
    throw Error('difference or label collision');
  const trueCounts=anchors.map(a=>labels.reduce((acc,t)=>acc+Number(ds.has(a+t)),0));
  for(let j=0;j<labels.length;j++) {
    const mask=anchors.map((a,i)=>ds.has(a+labels[j])?i:-1).filter(i=>i>=0);
    if(mask.join(',')!==bins[j].slice().sort((a,b)=>a-b).join(',')) throw Error('wrong support');
  }
  if(trueCounts.join(',')!==witnessCounts.join(',')) throw Error('minimax witness');
  const score=Math.min(...trueCounts.map((v,i)=>weights[i]*v));
  if(score!==120||[1,2,3,4,5].reduce((s,w)=>s+Math.ceil(121/w),0)<=2*width)
    throw Error('optimality certificate');
  return {histograms,adversarialPalette:{anchors:anchors.map(String),size:width,
    sites:sites.length,maxSite:sites.at(-1).toString(),positiveDifferences:ds.size,
    seedTripleCount:35,verifiedForcedSeparation:true,counts:trueCounts,
    minimaxNumerator:score,minimaxDenominator:width,creditUsed:2*width}};
}

if(typeof process!=='undefined'&&process.argv) console.log(JSON.stringify(main(),null,2));
