import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';

function physicalSpacing(data) {
  function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
  function pos(a,m) { return (a%m+m)%m; }
  function inverse(a,m) {
    let [x,y]=[1n,0n], [r,s]=[a,m];
    while (s) { const q=r/s; [x,y]=[y,x-q*y]; [r,s]=[s,r-q*s]; }
    if (r!==1n) throw Error("noninvertible CRT coordinate");
    return pos(x,m);
  }
  function combine(entries) {
    let value=0n, period=1n;
    for(const [p,r] of entries) {
      if(gcd(p,period)!==1n) throw Error("duplicate label");
      value+=period*pos((r-value)*inverse(pos(period,p),p),p);
      period*=p;
    }
    return [value,period];
  }
  const records=Object.entries(data).flatMap(([rank,d])=>d.cylinders.map((c,i)=>({rank:Number(rank),i,gap:d.gap,holes:c.holes,fixed:new Map(c.fixed.map(([p,r])=>[BigInt(p),BigInt(r)]))})));
  const best={}, byRank={};
  function observe(table,name,value,source) {
    if(!table[name]||value<BigInt(table[name].distance)) table[name]={distance:String(value),witness:source};
  }
  function witness(a,b,h) {
    const common=new Map(a.fixed);
    for(const [p,r] of b.fixed) {
      if(common.has(p)&&pos(common.get(p)+h-r,p)!==0n)throw Error("incompatible physical shift");
      common.set(p,pos(r-h,p));
    }
    const [base,period]=combine(common), left=base||period, right=left+h;
    if(![...a.fixed].every(([p,r])=>left%p===r)||![...b.fixed].every(([p,r])=>right%p===r))throw Error("witness readback failed");
    return {leftRank:a.rank,leftCylinder:a.i,rightRank:b.rank,rightCylinder:b.i,left:String(left),right:String(right),pairPeriod:String(period)};
  }
  for(const a of records)for(const b of records) {
    const constraints=[...a.fixed].filter(([p])=>b.fixed.has(p)).map(([p,r])=>[p,b.fixed.get(p)-r]);
    const [d,m]=combine(constraints),h=d||m;
    if(h<=BigInt(a.gap))throw Error("different intervals overlap");
    const inter=h-BigInt(a.gap), ah=a.holes, bh=b.holes;
    const phase=[a,b,h];
    const score={start:h,interval:inter};
    if(ah.length&&bh.length)score.freeSite=h+BigInt(Math.min(...bh)-Math.max(...ah));
    for(const [key,n] of Object.entries(score)){
      observe(best,key,n,phase);
      if(a.rank===b.rank){byRank[a.rank]||={};observe(byRank[a.rank],key,n,phase);}
    }
  }
  for(const table of [best,...Object.values(byRank)])for(const row of Object.values(table))row.witness=witness(...row.witness);
  return {orderedPairs:records.length**2,global:best,withinRank:byRank};
}

function verifyByProgressions(data, reference) {
  function gcd(a,b) {
    while (b) [a,b]=[b,a%b];
    return a;
  }
  function progression(fixed) {
    let x=0n, m=1n;
    for (const [p,r] of fixed) {
      const q=BigInt(p);
      while (x%q!==BigInt(r)) x+=m;
      m*=q;
    }
    return {x,m};
  }
  const records=Object.entries(data).flatMap(([rank,v])=>v.cylinders.map(c=>({
    rank, gap:v.gap, holes:c.holes, ...progression(c.fixed)
  })));
  const global={}, byRank={};
  function minimum(table,key,value) {
    if (!(key in table)||value<table[key]) table[key]=value;
  }
  for (const a of records) for (const b of records) {
    const period=gcd(a.m,b.m);
    let distance=(b.x-a.x)%period;
    if (distance<=0n) distance+=period;
    const values={start:distance,interval:distance-BigInt(a.gap)};
    if (a.holes.length && b.holes.length) {
      values.freeSite=distance+BigInt(Math.min(...b.holes)-Math.max(...a.holes));
    }
    for (const [key,n] of Object.entries(values)) {
      minimum(global,key,n);
      if (a.rank===b.rank) minimum(byRank[a.rank]??={},key,n);
    }
  }
  for (const [key,n] of Object.entries(global)) assert.equal(String(n),reference.global[key].distance);
  for (const [rank,table] of Object.entries(byRank)) for (const [key,n] of Object.entries(table)) {
    assert.equal(String(n),reference.withinRank[rank][key].distance);
  }
}

function checkRadicals(data, answer, radicals) {
  function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
  function prime(p) {
    if (!Number.isInteger(p)||p<2) return false;
    for(let d=2;d*d<=p;d++) if (p%d===0) return false;
    return true;
  }
  const witness=answer.global.start.witness;
  for(const [j,row] of radicals.entries()){
    const key=j===0?'left':'right', n=BigInt(witness[key]), modulus=BigInt(row.radical);
    assert.equal(row.k,witness[key+'Rank']);
    assert.equal(new Set(row.factors).size,row.k);
    assert.ok(row.factors.every(prime));
    assert.equal(row.factors.reduce((m,p)=>m*BigInt(p),1n),modulus);
    const units=[];
    const length=data[row.k].gap;
    for(let t=0;t<=length;t++) if(gcd(n+BigInt(t),modulus)===1n) units.push(t);
    assert.deepEqual(units,[0,length]);
  }
}
const read = name => JSON.parse(readFileSync(new URL(name,import.meta.url)));
const data = read('physical-starts.json'), receipt=read('physical-spacing.json');
const answer=physicalSpacing(data);
assert.deepEqual(answer,receipt.census);
verifyByProgressions(data,answer);
checkRadicals(data,answer,receipt.explicitModuli);
console.log(JSON.stringify({orderedPairs:answer.orderedPairs,global:answer.global}));