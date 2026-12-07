'use strict';

function multisets(n, limit, visit) {
  const row = [];
  function descend(start) {
    visit(row);
    if (row.length === limit) return;
    for (let i = start; i < n; ++i) {
      row.push(i);
      descend(i);
      row.pop();
    }
  }
  descend(0);
}

function comparisons(h, p, q, length) {
  const coefficients = Array.from({length: length + 1}, (_, i) =>
    BigInt(p) ** BigInt(i) * BigInt(q) ** BigInt(length - i));
  const sums = new Map();
  let samples = 0, adjacent = 0;
  multisets(length + 1, h, indices => {
    ++samples;
    const sum = indices.reduce((s, i) => s + coefficients[i], 0n);
    for (const other of sums.get(sum) || []) {
      const [short, long] = other.length < indices.length ? [other, indices] : [indices, other];
      const valid = p === h && q === h - 1 && long.length === h &&
        short.length === h - 1 && long.every(i => i === long[0]) &&
        short.every(i => i === long[0] + 1);
      if (!valid) throw Error('unexpected collision '+JSON.stringify({h,p,q,length,indices,other}));
      ++adjacent;
    }
    if (!sums.has(sum)) sums.set(sum, []);
    sums.get(sum).push(indices.slice());
  });
  if (adjacent !== (p === h ? length : 0)) throw Error('missing adjacent ambiguity');
  return {samples, adjacent};
}

function bThree(row) {
  if (new Set(row).size !== row.length) return false;
  const seen = new Set();
  for (let i=0; i<row.length; ++i) for (let j=i; j<row.length; ++j)
    for (let k=j; k<row.length; ++k) {
      const s = row[i] + row[j] + row[k];
      if (seen.has(s)) return false;
      seen.add(s);
    }
  return true;
}

function independent(chain) {
  const outputs = [];
  for (let mask=0; mask<(1<<chain.length); ++mask) {
    if (mask & (mask>>1)) continue;
    outputs.push(chain.filter((_, i) => mask & (1<<i)));
  }
  return outputs;
}

function sample() {
  const seeds=[[0,2,7],[1,4,11],[0,1,4]];
  let row=[0,1,4], grafts=seeds.map(s=>s.slice());
  const chains=[];
  for (const [p,q,n,L] of [[3,2,-1,3],[5,2,11,2],[3,2,-7,3],[7,4,0,2]]) {
    const co=Array.from({length:L+1},(_,i)=>p**i*q**(L-i));
    let tries=0;
    for(let u=1+Math.floor(((p-q)*Math.max(...row,...seeds.flat())-n)/co[0]);; ++u) {
      if(++tries>100000) throw Error('parameter exhaustion');
      const chain=co.map(c=>(n+c*u)/(p-q));
      if(!chain.every(Number.isSafeInteger)) continue;
      if(!bThree([...row,...chain])) continue;
      const choices=independent(chain);
      if(!grafts.every(g=>choices.every(c=>bThree([...g,...c])))) continue;
      grafts=grafts.flatMap(g=>choices.map(c=>g.concat(c)));
      row=row.concat(chain);
      for(let i=1;i<chain.length;++i)
        if(p*chain[i-1]-q*chain[i]!==n) throw Error('chain label');
      chains.push({p,q,n,u,chain,tested:tries});
      break;
    }
  }
  let distinctSourceChecks=0;
  for(const [p,q] of [[3,2],[5,2],[7,4]]) {
    const labels=new Map();
    for(const x of row) for(const y of row) {
      const n=p*x-q*y;
      if(!labels.has(n)) labels.set(n,[]);
      labels.get(n).push(x);
    }
    const supports=[...labels.values()];
    for(let i=0;i<supports.length;++i) for(let j=i+1;j<supports.length;++j) {
      if(supports[i].filter(x=>supports[j].includes(x)).length>1) throw Error('multiple source intersection');
      ++distinctSourceChecks;
    }
  }
  return {row,chains,seedCount:seeds.length,independentGrafts:grafts.length,distinctSourceChecks};
}

function gcd(a,b){while(b) [a,b]=[b,a%b];return a;}
function verify() {
  let families=0,multisetsTested=0,adjacentAmbiguities=0;
  for(let h=2;h<=7;++h) for(let L=1;L<=7;++L)
    for(let p=h;p<=h+3;++p) for(let q=1;q<p;++q) {
      if(gcd(p,q)!==1 || p+q<2*h-1) continue;
      const result=comparisons(h,p,q,L);
      ++families; multisetsTested+=result.samples; adjacentAmbiguities+=result.adjacent;
    }
  return {command:'node verify_two_dilate_chains.js',families,multisetsTested,adjacentAmbiguities,...sample()};
}
if (typeof module !== 'undefined' && require.main===module) process.stdout.write(JSON.stringify(verify(),null,2)+'\n');
