'use strict';
const assert=require('node:assert/strict');
const pop=x=>{let s=0;while(x){s++;x&=x-1;}return s;};
const bit=(m,x)=>(m>>>x)&1;
const masks=Array.from({length:256},(_,v)=>v).filter(v=>pop(v)===5);
const fhat=(m,c)=>{let v=0;for(let x=0;x<8;x++)v+=(pop(x&c)%2?-1:1)*bit(m,x);return v;};
const rows=[],counts={A:0,B:0,C:0};
for(const f of masks){
 const co=Array.from({length:8},(_,c)=>fhat(f,c)), ell=co.findIndex(v=>Math.abs(v)===3);
 assert.notEqual(ell,-1);
 assert.deepEqual(co.slice(1).map(Math.abs).sort((a,b)=>a-b),[1,1,1,1,1,1,3]);
 const fullHalf=Math.sign(co[ell]);
 const exceptional=Array.from({length:8},(_,x)=>x).filter(x=>bit(f,x) && (pop(ell&x)%2?-1:1)!==fullHalf);
 assert.equal(exceptional.length,1);
 for(const d of [0,1,2,3,4,5,6,7]){
  let occupied=0,absent=0;
  for(let x=0;x<8;x++){
   if(bit(f,x)&&bit(f,x^d))occupied|=1<<x;
   if(!bit(f,x)&&!bit(f,x^d))absent|=1<<x;
  }
  const type=d===0?'A':pop(d&ell)%2?'C':'B';counts[type]++;
  assert.equal(pop(occupied),{A:5,B:4,C:2}[type]);
  assert.equal(pop(absent),{A:3,B:2,C:0}[type]);
  if(type==='C')assert.equal(occupied,(1<<exceptional[0])|(1<<(exceptional[0]^d)));
  rows.push({f,co,ell,d,occupied,absent,type});
 }
}
const pairs={},incidence={pairs:0};
for(let t=0;t<=3;t++){
 const q=1<<t;
 const project=m=>{let u=0;for(let x=0;x<8;x++)if(bit(m,x))u|=1<<(x%q);return u;};
 const projectRows=rows.map(r=>({...r,o:project(r.occupied),z:project(r.absent)}));
 for(const a of projectRows)for(const b of projectRows){
  if((a.d%q)!==(b.d%q)||(a.o&b.o)||(a.z&b.z)||(a.o&b.z)||(a.z&b.o))continue;
  const type=a.type+b.type;pairs[type]=(pairs[type]||0)+1;
  assert.equal(a.type==='C'||b.type==='C',true);
  assert.ok(a.type!=='A'&&b.type!=='A');
  if(a.type==='B'){
   assert.equal(b.type,'C');
   assert.ok(a.ell<q);
   assert.notEqual(b.ell,a.ell);
   assert.equal(b.co[a.ell],-Math.sign(a.co[a.ell]));
   incidence.pairs++;
  }
 }
}
console.log(JSON.stringify({fiveOfEightRows:masks.length,shiftTypes:counts,zeroCovariancePairs:pairs,distinguishedTransfers:incidence.pairs},null,2));
