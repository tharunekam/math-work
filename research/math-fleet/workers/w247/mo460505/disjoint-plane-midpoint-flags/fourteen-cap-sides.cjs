'use strict';
const assert=require('node:assert/strict');
const {models}=require('./pasch-cone-fillings.cjs');
const pts=Array.from({length:13},(_,i)=>i);
function local(model) {
  const counts={}, thirdMatching={};
  for(let a=0;a<13;a++)for(let x=0;x<a;x++){
    const c=model.op[a][x], available=new Set(pts.filter(v=>v!==a&&v!==x&&v!==c));
    while(available.size) {
      const orbit=[[...available][0]];
      for(let i=0;i<orbit.length;i++)for(const center of [a,x]){
        const y=model.op[center][orbit[i]];
        if(!orbit.includes(y))orbit.push(y);
      }
      for(const v of orbit)available.delete(v);
      const n=orbit.length;
      assert.ok([4,6,10].includes(n));
      counts[n]=(counts[n]||0)+1;
      if(n===10)continue;
      assert.ok(model.lines.every(l=>!l.every(v=>orbit.includes(v))));
      const k=orbit.filter(v=>orbit.includes(model.op[c][v])).length/2;
      assert.equal(k,n===4?0:1);
      thirdMatching[n]=k;
    }
  }
  return {counts,thirdMatching};
}
function fiveLinkShapes() {
  const accepted=[];
  for(let a=1;a<=14;a++)for(let b=1;b<=15-a;b++)
    for(let c=1;c<=16-a-b;c++)for(let d=1;d<=17-a-b-c;d++) {
      const e=[a,b,c,d,18-a-b-c-d], v=e.map((x,i)=>x+e[(i+4)%5]);
      if(e.every((x,i)=>14*x<=v[i]*v[(i+1)%5])) {
        const disjoint=e.reduce((s,x,i)=>s+x*e[(i+2)%5],0);
        assert.equal(disjoint,64);
        accepted.push({e,disjoint});
      }
    }
  assert.equal(accepted.length,5);
  return accepted;
}
const traces=[26,27].map(q=>{
  const R=53-q, available=R*(13-Math.ceil(q/3));
  const rows=[];
  for(let c4=0;c4<=13;c4++)for(let c3=0;c3<=26;c3++) {
    const c2=78-6*c4-3*c3;
    if(c2>=0&&8*c4+9*c3+8*c2<=available)rows.push([c2,c3,c4]);
  }
  assert.deepEqual(rows,[[0,0,13]]);
  return {q,available,rows};
});
console.log(JSON.stringify({models:models.map(local),traces,cycle:fiveLinkShapes()},null,2));
