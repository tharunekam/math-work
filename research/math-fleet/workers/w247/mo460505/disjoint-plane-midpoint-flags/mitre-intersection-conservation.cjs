'use strict';
const assert=require('node:assert/strict');
const {choose,signedEnergyCertificate}=require('./nine-direction-graph.cjs');
const {models,range}=require('./pasch-cone-fillings.cjs');
function localOverlap(m){
  let overlaps=0;const rootCounts=[0,0,0];
  for(const z of range(13)){
    const rays=m.lines.filter(l=>l.includes(z));const marks=[];
    for(const l of m.lines)if(!l.includes(z)){
      const other=l.map(x=>m.op[z][x]);
      if(Math.min(...l)<Math.min(...other)&&m.lines.some(t=>t.every(x=>other.includes(x))))marks.push(l.map(x=>rays.findIndex(t=>t.includes(x))));
    }
    assert.ok(marks.length<=2);rootCounts[marks.length]++;
    if(marks.length===2){const common=marks[0].filter(x=>marks[1].includes(x)).length;assert.equal(common,2);overlaps+=common;}
  }return {rootCounts,overlaps};
}
const local=models.map(localOverlap);
assert.deepEqual(local,[{rootCounts:[13,0,0],overlaps:0},{rootCounts:[6,4,3],overlaps:6}]);
function audit(g) {
  const d13=g?58:78,i13=g?48:78;
  const freq=[
    {m:0,b:0,c:0,n:2},{m:1,b:0,c:0,n:402},
    {m:1,b:1,c:0,n:714-240*g},{m:1,b:0,c:1,n:240*g},
    {m:2,b:2,c:0,n:267+360*g},{m:2,b:0,c:0,n:735-360*g}
  ];
  const sum=f=>freq.reduce((w,t)=>w+t.n*f(t),0);
  const E=sum(t=>2*t.m*t.m),B=sum(t=>2*t.m*t.b),C=sum(t=>2*t.m*t.c),J=2*E+B+C;
  assert.deepEqual([sum(t=>1),sum(t=>t.m),sum(t=>t.b),sum(t=>t.c)],[2120,3120,1248+480*g,240*g]);
  assert.equal(C,480*g);
  // All entries of the following arrays are in twentieths.
  const S0=J/6,T0=1000+160*g;
  const c2=S0-3*T0,c1=338*20-2*c2-3*T0,c0=214*20-c1-c2-T0;
  const w5=18*g;
  const row0=[c0+4*w5,c1-15*w5,c2+20*w5,T0-10*w5,0,w5];
  const x=S0/2-1560+24*i13;
  const row3=[0,0,0,520+x,5200-2*x,x];
  const S1=40560-S0-x,T1=20800+48*d13-T0-3*x;
  const e5=600+320*g,e4=21840-S1+T1-4*e5,e3=T1-4*e4-10*e5;
  const e2=S1-3*e3-6*e4-10*e5,e1=16380-e2-e3-e4-e5;
  const rows=[[0,row0],[1,[0,e1,e2,e3,e4,e5]],[3,row3]];
  const cells=rows.flatMap(([h,row])=>row.map((n,s)=>({h,s,count:BigInt(n)})).filter(x=>x.count>0n));
  assert.ok(rows.every(([,v])=>v.every(n=>Number.isInteger(n)&&n>=0)));
  const mom=f=>cells.reduce((w,y)=>w+y.count*f(y.s,y.h),0n);
  [6595,16835,18330,10530+12*d13].forEach((n,j)=>assert.equal(mom(s=>choose(s,j)),4n*BigInt(n)));
  assert.equal(mom((s,h)=>BigInt(h*(s-1))),20n*3588n);
  assert.equal(mom((s,h)=>choose(h,2)*BigInt(s-2)),20n*1638n);
  assert.equal(mom((s,h)=>BigInt(h)*choose(s-1,2)),4n*BigInt(15990+12*i13));
  for(const [h,mass,first] of [[0,214,338],[1,819,1911],[3,286,1118]]){
    assert.equal(mom((s,t)=>BigInt(t===h)),20n*BigInt(mass));
    assert.equal(mom((s,t)=>BigInt(t===h?s:0)),20n*BigInt(first));
  }
  // Entries count cells in twentieths. The size-five disjoint cells each
  // contain two intersecting switched lines. The other marked cells contain one.
  const marks=[{h:0,s:3,m:1,count:44*g},{h:0,s:5,m:2,count:18*g},
    {h:1,s:4,m:1,count:72*g},{h:1,s:5,m:1,count:328*g}];
  for(const v of marks)assert.ok(v.count<=rows.find(([h])=>h===v.h)[1][v.s]);
  const marked=f=>marks.reduce((w,v)=>w+v.count*f(v),0);
  assert.deepEqual([0,1,3].map(h=>marked(v=>v.h===h?v.m:0)),[80*g,400*g,0]);
  assert.equal(marked(v=>v.m*(v.s-v.h-3)),400*g);
  assert.equal(marked(v=>v.m*(v.m-1)/2),18*g);
  // At the fully noncyclic averaged endpoint there are 110 rooted mitres,
  // five on each of 66 rays. Each ray has one repeated host and three single hosts.
  assert.equal(18*660/20,66*(5*4/2-1));
  assert.equal(mom((s,h)=>h?0n:choose(s,2))*120n,20n*BigInt(J));
  assert.equal(mom((s,h)=>h?0n:choose(s,3))*120n-20n*BigInt(C),20n*240n*BigInt(25+2*g));
  // Triangles of coplanar disjoint lines may be taken monochromatic in
  // the degree-two layer. No pair type C lies in such a triangle.
  assert.equal((267+360*g)%3,0);assert.equal((735-360*g)%3,0);
  const reciprocity=sum(t=>3*(t.m===1&&t.b+t.c===0)+6*(t.m===0));
  assert.ok(reciprocity+1075*g>=470);
  const signed=signedEnergyCertificate([...cells,{h:13,s:13,count:20n}]);
  return {meanDoubledNumeratorOver13:d13,meanTouchingNumeratorOver13:i13,noncyclic:g,windowFrequencies:freq,rowsInTwentieths:rows,
    markedCellsInTwentieths:marks,disjoint240PartnerTotals:{E,B,C,J},signed};
}
const corners=[0,1].map(audit);
const pairCount=x=>x*(x-1)/2;
const minPairs=(sum,slots)=>{const q=Math.floor(sum/slots),r=sum%slots;return (slots-r)*pairCount(q)+r*pairCount(q+1);};
let ceiling=0;for(let t=0;t<=286;t++)if(minPairs(3*t,66)-2*Math.floor(t/2)<=12*t)ceiling=t;
assert.equal(ceiling,212);
const minAllNoncyclic=minPairs(30*1463,8778)-6*1463;assert.equal(minAllNoncyclic,79002);
console.log(JSON.stringify({coefficientDenominator:20,offDiagonalMaximum:5,localMitreCounts:local,rootCeilingIfMaximumFive:ceiling,minimumAllNoncyclicIntersectingMitrePairs:minAllNoncyclic,corners},null,2));
