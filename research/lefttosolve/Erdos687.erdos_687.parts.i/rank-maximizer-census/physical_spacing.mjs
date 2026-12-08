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
function consecutiveDistances(data) {
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 function rat(a,b){const g=gcd(a<0n?-a:a,b);return [a/g,b/g]}
 function add([a,b],[c,d]){return rat(a*d+b*c,b*d)}
 function crt(f){let x=0n,p=1n;for(const[q0,r0]of f){const q=BigInt(q0),r=BigInt(r0);while(x%q!==r)x+=p;p*=q;}return[x,p]}
 function intersects(A,B){let f=new Map(A);for(const [p,r] of B){if(f.has(p)&&f.get(p)!==r)return null;f.set(p,r)}return [...f].sort((x,y)=>x[0]-y[0])}
 const c24=data[24].cylinders.map(c=>crt(c.fixed)).sort((x,y)=>x[0]<y[0]?-1:1);
 if(c24.length!==2||c24[0][1]!==c24[1][1])throw Error("rank 24 projection changed");
 const [a,P]=c24[0],[b]=c24[1], gaps=[b-a,P+a-b];
 const fixed=[a,b], others=Object.entries(data).filter(([k])=>k!=='24');
 let allTotal=[0n,1n],parts=[[0n,1n],[0n,1n]],intersections=0;
 for(const [k,row] of others){
   allTotal=add(allTotal,rat(P*BigInt(row.density[0]),BigInt(row.density[1])));
   let weighted=[];
   function append(from,conditions,sign){
      for(let i=from;i<row.cylinders.length;i++){let ext=intersects(conditions,row.cylinders[i].fixed);
        if(!ext)continue;
        weighted.push([...crt(ext),sign]);append(i+1,ext,-sign);
      }
   }
   append(0,[],1n); intersections+=weighted.length;
   let recovered=[0n,1n];
   for(const [u,m,sgn]of weighted){
     recovered=add(recovered,[sgn,m]);const g=gcd(P,m);
     for(let i=0;i<2;i++){let h=(u-fixed[i])%g;if(h<=0n)h+=g;
       const n=h<gaps[i]?1n+(gaps[i]-1n-h)/g:0n;
       parts[i]=add(parts[i],rat(sgn*n*g,m));
     }
   }
   if(recovered.map(String).join('/')!==row.density.join('/'))throw Error('rank density fails at '+k);
 }
 const check=add(parts[0],parts[1]);if(check[0]!==allTotal[0]||check[1]!==allTotal[1])throw Error('rank-24 partition failed');
 const i=gaps[0]>gaps[1]?0:1;
 const upperReceived=others.map(([k,r])=>BigInt(r.firstStart)).reduce((s,t)=>s<t?s:t);
 if(fixed[i]+gaps[i]>=upperReceived)throw Error('first large gap not empty');
 return {period:String(P),startPhases:fixed.map(String),gapDistances:gaps.map(String),largest:String(gaps[i]),earlyWitness:[fixed[i],fixed[i]+gaps[i]].map(String),higherRankIntersectionTerms:intersections,expectedExtraStarts:parts.map(row=>row.map(String)),expectedAcrossPeriod:allTotal.map(String)};
}

const read = name => JSON.parse(readFileSync(new URL(name,import.meta.url)));
const data = read('physical-starts.json'), receipt=read('physical-spacing.json');
const answer=physicalSpacing(data);
assert.deepEqual(answer,receipt.census);
assert.deepEqual(consecutiveDistances(data),receipt.consecutive);
verifyByProgressions(data,answer);
checkRadicals(data,answer,receipt.explicitModuli);
console.log(JSON.stringify({orderedPairs:answer.orderedPairs,global:answer.global}));