'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const crypto = require('node:crypto');
const table = [0xcd, 0xa7, 0xf4, 0x9e, 0xd3, 0xb9, 0xea, 0x7f];
const bit = (x, i) => (x >>> i) & 1;
const entry = (u, v) => bit(table[u], v);
const parity = x => { let p=0; while(x) { p ^= 1; x &= x-1; } return p; };
const syndrome = x => { let u=0; for(let i=0;i<8;i++) if(bit(x,i)) u^=i; return u; };
const edge = (x,i) => {
  const even = x ^ (parity(x) << i);
  const u = syndrome(even);
  return entry(u,u^i);
};
let rectangles=0;
for(let d=1;d<8;d++) for(let u=0;u<8;u++) for(let v=0;v<8;v++) {
  if(u>(u^d) || v>(v^d)) continue;
  assert.equal(entry(u,v)^entry(u^d,v)^entry(u,v^d)^entry(u^d,v^d),1);
  rectangles++;
}
const counts=Array(8).fill(0), rank=[], faces=Array(5).fill(0);
for(let i=0;i<8;i++) {
  let periods=0;
  for(let v=0;v<8;v++) {
    let ok=true;
    for(let u=0;u<8;u++) if(entry(u,u^i)!==entry(u^v,u^v^i)) ok=false;
    if(ok) periods++;
  }
  rank.push(3-Math.log2(periods));
}
for(let x=0;x<256;x++) for(let i=0;i<8;i++) {
  if(bit(x,i)) continue;
  assert.equal(edge(x,i),edge(x^(1<<i),i));
  counts[i]+=edge(x,i);
  for(let j=i+1;j<8;j++) {
    if(bit(x,j)) continue;
    faces[edge(x,i)+edge(x^(1<<j),i)+edge(x,j)+edge(x^(1<<i),j)]++;
  }
}
assert.deepEqual(counts,[112,80,80,80,80,80,80,80]);
assert.deepEqual(rank,Array(8).fill(3));
assert.equal(faces[0]+faces[2]+faces[4],0);
assert.equal(faces.reduce((a,b)=>a+b),1792);
const receipt={rectangles,counts,rank,faces,edges:counts.reduce((a,b)=>a+b)};
const sevenFacets=[];
for(let omitted=1;omitted<8;omitted++) {
  let total=0;
  for(let x=0;x<256;x++) if(!bit(x,omitted)) {
    for(let i=0;i<8;i++) if(i!==omitted && !bit(x,i)) total+=edge(x,i);
  }
  assert.equal(total,296); sevenFacets.push(total);
}
receipt.sevenFacets=sevenFacets;
if(process.argv[2]) {
  const raw=fs.readFileSync(process.argv[2]);
  const hash=crypto.createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex');
  assert.equal(hash,'a3f6e2662fef71dbc3226d9cebeb377cd52b6ce8');
  const hist={}, eligible=[];
  for(const line of raw.toString('utf8').trim().split('\n')) {
    if(line.startsWith('#')) continue;
    const cells=line.trim().split(/\s+/);
    const host=BigInt('0x'+cells[0]), ranks=[], sizes=[];
    for(let i=0;i<6;i++) {
      const row=Number((host>>BigInt(i*32))&0xffffffffn);
      const f=x=>bit(row,x);
      let periods=0, edges=0;
      for(let v=0;v<32;v++) {
        edges+=f(v);
        let ok=true;
        for(let x=0;x<32;x++) if(f(x)!==f(x^v)) ok=false;
        if(ok) periods++;
      }
      ranks.push(5-Math.log2(periods)); sizes.push(edges);
    }
    assert.deepEqual(sizes.sort((a,b)=>a-b),cells.slice(-6).map(Number));
    if(sizes.every(k=>k%4===0)) eligible.push(cells[0]);
    const r=Math.max(...ranks);hist[r]=(hist[r]||0)+1;
  }
  assert.deepEqual(hist,{4:22,5:100});assert.equal(eligible.length,19);
  receipt.q6Catalogue={classes:122, countCompatible:eligible.length, maxRankHistogram:hist};
}

// Two 3-probe quotients may share t independent coordinates. Suitable bases
// make the shared bits the low t bits; all other quotient bits are free.
const weight = x => { let s=0; while(x) { s++; x&=x-1; } return s; };
const allHigh=Array.from({length:256},(_,i)=>i).filter(s=>weight(s)>4);
let pairedShifts=0, squareFreePairs=0, zeroCovariancePairs=0;
for(let t=0;t<=3;t++) {
  const q=1<<t;
  const rows=[];
  for(const mask of allHigh) for(let d=0;d<8;d++) {
    const bins=Array.from({length:q},()=>[0,0,0]);
    let both=0, neither=0;
    for(let x=0;x<8;x++) {
      const c=bit(mask,x)+bit(mask,x^d);
      bins[x%q][c]++;
      if(c===2) both++;
      if(c===0) neither++;
    }
    if(neither) assert.equal(both>=4,true);
    rows.push({d,bins});
  }
  for(const a of rows) for(const b of rows) {
    if((a.d%q)!==(b.d%q)) continue;
    pairedShifts++;
    let full=0,empty=0,parallel=0;
    for(let c=0;c<q;c++) {
      full+=a.bins[c][2]*b.bins[c][2];
      empty+=a.bins[c][0]*b.bins[c][0];
      parallel+=a.bins[c][2]*b.bins[c][0]+a.bins[c][0]*b.bins[c][2];
    }
    if(full===0) {
      squareFreePairs++;
      assert.equal(empty,0);
      if(parallel===0) zeroCovariancePairs++;
    }
  }
}
receipt.twoRowQuotients={pairedShifts,squareFreePairs,zeroCovariancePairs};

console.log(JSON.stringify(receipt,null,2));
