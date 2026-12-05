#!/usr/bin/env node

// Search using the twelve signed coefficient bitsets and visit low set bits first.
function rankTwelveSpectrum(numerator, denominator) {
  const depth = 12;
  const limits = Array.from({length: depth + 1}, (_,i) => Math.floor(numerator * i ** 3 / denominator));
  const cap = BigInt(limits[depth]);
  const nodes = Array(depth + 1).fill(0);
  const levels = new Map();
  const gcd = (a,b) => b === 0 ? a : gcd(b,a % b);
  function extend(old,x) {
    const p = BigInt(x), q = cap-p;
    const z = [...old];
    for (let i=0;i<4;i++) for (let j=1;j<=2;j++) z[3*i+j] |= z[3*i+j-1] << q;
    for (let i=1;i<4;i++) for (let j=0;j<=2;j++) z[3*i+j] |= z[3*i+j-3] << p;
    return z;
  }
  function record(row) {
    let a=0,b=1;
    for(let i=0;i<row.length;i++) {
      const den=(i+1)**3;
      if(row[i]*b>a*den){a=row[i];b=den;}
    }
    const g=gcd(a,b);a/=g;b/=g;
    const key=a+"/"+b,h=levels.get(key)??{numerator:a,denominator:b,count:0,examples:[]};
    h.count++;
    if(h.examples.length<24)h.examples.push([...row]);
    levels.set(key,h);
  }
  function visit(row,s) {
    const n=row.length;
    nodes[n]++;
    if(n===depth){record(row);return;}
    const mask=(1n<<BigInt(limits[n+1]+1))-1n;
    const lower=(1n<<BigInt(row[n-1]+1))-1n;
    const blocked=s[11]>>(2n*cap), two=s[10]>>cap;
    let a=mask & ~(lower|blocked);
    while(a>0n) {
      const low=a & -a, x=low.toString(2).length-1;
      a-=low;
      if(((two>>BigInt(2*x))&1n)===0n)visit([...row,x],extend(s,x));
    }
  }
  const grid=Array(12).fill(0n);grid[0]=1n;
  visit([0],extend(grid,0));
  const prices=[...levels.values()].sort((x,y)=>x.numerator*y.denominator-y.numerator*x.denominator);
  return {cap:[numerator,denominator],deadlines:limits.slice(1),depth_histogram:nodes.slice(1),price_levels:prices};
}

// Search independently using ordinary one-, two-, and three-sum sets and visit high bits first.
function directRankTwelve(numerator, denominator) {
  const K = 12;
  const caps = Array.from({length: K+1}, (_,i) => Math.floor(numerator * i**3 / denominator));
  const hist = Array(K+1).fill(0), rows = [];
  function walk(row, oneSum, twoSum, threeSum) {
    const k=row.length;
    hist[k]++;
    if(k===K){rows.push([...row]);return;}
    let twiceMask=0n, onceMask=0n;
    for(const a of row)twiceMask |= threeSum >> BigInt(a);
    for(const a of row)onceMask |= twiceMask >> BigInt(a);
    const high=(1n<<BigInt(caps[k+1]+1))-1n;
    const low=(1n<<BigInt(row[k-1]+1))-1n;
    let choices=high & ~(low|onceMask);
    while(choices>0n) {
      const x=choices.toString(2).length-1, shift=BigInt(x);
      choices-=1n<<shift;
      if((twiceMask & (1n<<(2n*shift)))!==0n)continue;
      const singles=oneSum | (1n<<shift);
      const pairs=twoSum | (singles<<shift);
      const triples=threeSum | (pairs<<shift);
      row.push(x); walk(row,singles,pairs,triples); row.pop();
    }
  }
  walk([0],1n,1n,1n);
  const results=rows.map(row=>{
    const seen=new Map();
    for(let i=0;i<K;i++)for(let j=i;j<K;j++)for(let k=j;k<K;k++){
      const total=row[i]+row[j]+row[k];
      if(seen.has(total))throw new Error("repeated triple: "+row);
      seen.set(total,[i,j,k]);
    }
    let index=0;
    for(let i=1;i<K;i++)if(row[i]*(index+1)**3>row[index]*(i+1)**3)index=i;
    return {row,critical_rank:index+1,critical_entry:row[index],unordered_triples:seen.size};
  });
  results.sort((a,b)=>a.critical_entry*b.critical_rank**3-b.critical_entry*a.critical_rank**3);
  return {depth_histogram:hist.slice(1),survivors:results};
}

function compare() {
  const incremental = rankTwelveSpectrum(51, 100);
  const direct = directRankTwelve(51, 100);
  const recorded = incremental.price_levels.map(level => level.examples[0]);
  if (JSON.stringify(direct.depth_histogram) !== JSON.stringify(incremental.depth_histogram)) {
    throw new Error("The independent rank histograms disagree");
  }
  if (incremental.price_levels.some(level => level.count !== 1) ||
      JSON.stringify(direct.survivors.map(hit => hit.row)) !== JSON.stringify(recorded)) {
    throw new Error("The independent terminal rows disagree");
  }
  return {
    explored_rows_including_terminals: direct.depth_histogram.reduce((a,b) => a+b, 0),
    fixed_deadline: incremental.cap,
    term_deadlines: incremental.deadlines,
    depth_histogram: direct.depth_histogram,
    price_levels: incremental.price_levels.map((level, i) => ({
      numerator: level.numerator,
      denominator: level.denominator,
      multiplicity: level.count,
      ...direct.survivors[i]
    })),
    isolation_gap: {numerator: 544, denominator: 107811}
  };
}

console.log(JSON.stringify(compare(), null, 2));
