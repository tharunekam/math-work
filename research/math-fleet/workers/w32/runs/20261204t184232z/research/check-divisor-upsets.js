// Exact max-flow test on the divisibility poset of split-only integers up to X.
// Run with Node on the command line. No external packages are used.
"use strict";

function buildPoset(limit) {
  const least = new Int32Array(limit + 1);
  const splitPrimes = [];
  for (let p = 2; p <= limit; p++) {
    if (least[p] !== 0) continue;
    if (p % 4 === 1) splitPrimes.push(p);
    for (let j = p; j <= limit; j += p) {
      if (!least[j]) least[j] = p;
    }
  }

  const vertices = [], ids = new Int32Array(limit + 1);
  ids.fill(-1);
  const representedCount = new Int32Array(limit + 1);
  const noSplitCount = new Int32Array(limit + 1);
  for (let n = 1; n <= limit; n++) {
    let m = n, represented = true, splitOnly = true, noSplit = true;
    while (m > 1) {
      const p = least[m];
      let exponent = 0;
      while (m % p === 0) {
        m /= p;
        exponent++;
      }
      if (p % 4 === 1) noSplit = false;
      else splitOnly = false;
      if (p % 4 === 3 && exponent % 2 === 1) represented = false;
    }
    representedCount[n] = representedCount[n-1] + Number(represented);
    noSplitCount[n] = noSplitCount[n-1] + Number(represented && noSplit);
    if (splitOnly) {
      ids[n] = vertices.length;
      vertices.push(n);
    }
  }

  const arrows = [];
  for (const a of vertices) {
    for (const p of splitPrimes) {
      if (a * p > limit) break;
      arrows.push([ids[a], ids[a*p]]);
    }
  }
  const v = vertices.map(a => representedCount[Math.floor(limit/a)]);
  const w = vertices.map(a => noSplitCount[Math.floor(limit/a)]);
  return {vertices, arrows, v, w};
}

function verify(limit) {
  const {vertices, arrows, v, w} = buildPoset(limit);
  const n = vertices.length, source = n, sink = n + 1;
  const num = v.reduce((x,y)=>x+y,0);
  const den = w.reduce((x,y)=>x+y,0);
  const graph = Array.from({length:n+2}, () => []);

  function addEdge(from, to, cap) {
    const f = {to, cap, reverse:graph[to].length};
    const r = {to:from, cap:0, reverse:graph[from].length};
    graph[from].push(f);
    graph[to].push(r);
  }

  let supply = 0;
  for (let i = 0; i < n; i++) {
    const h = den*v[i] - num*w[i];
    if (!Number.isSafeInteger(den*v[i]) || !Number.isSafeInteger(num*w[i])) {
      throw new Error("Capacity product is outside the exact integer range");
    }
    if (h > 0) {
      supply += h;
      addEdge(source,i,h);
    } else if (h < 0) {
      addEdge(i,sink,-h);
    }
  }
  if (!Number.isSafeInteger(supply+1)) throw new Error("Unsafe capacity sum");
  for (const [i,j] of arrows) addEdge(i,j,supply+1);

  const level = new Int32Array(n+2), next = new Int32Array(n+2);
  function hasPath() {
    level.fill(-1); level[source]=0;
    const queue=[source];
    for (let at=0; at<queue.length; at++) {
      const i=queue[at];
      for (const e of graph[i]) {
        if (e.cap>0 && level[e.to]<0) {
          level[e.to]=level[i]+1;
          queue.push(e.to);
        }
      }
    }
    return level[sink]>=0;
  }

  function send(i,cap) {
    if (i===sink) return cap;
    for (; next[i]<graph[i].length; next[i]++) {
      const e=graph[i][next[i]];
      if (!e.cap || level[e.to]!==level[i]+1) continue;
      const pushed=send(e.to,Math.min(cap,e.cap));
      if (pushed) {
        e.cap-=pushed;
        graph[e.to][e.reverse].cap+=pushed;
        return pushed;
      }
    }
    return 0;
  }

  let flow=0;
  while (hasPath()) {
    next.fill(0);
    let pushed;
    while ((pushed=send(source,supply-flow))>0) flow+=pushed;
  }
  return {limit,vertices:n,num,den,supply,flow,allUpwardSetsPass:flow===supply};
}

function run() {
  for(let n=1;n<=2000;n++) {
    const row=verify(n);
    if(!row.allUpwardSetsPass) throw new Error(JSON.stringify(row));
  }
  const rows=[5000,10000,30000,100000,250000,390625,500000,1000000].map(verify);
  if(rows.some(x=>!x.allUpwardSetsPass)) throw new Error(JSON.stringify(rows));
  return {interval:[1,2000],everyIntegerInIntervalPasses:true,rows};
}

process.stdout.write(JSON.stringify(run(), null, 2) + "\n");
