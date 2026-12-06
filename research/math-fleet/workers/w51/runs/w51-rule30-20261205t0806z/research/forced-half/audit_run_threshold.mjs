import assert from 'node:assert/strict';

const rows=[[1,1,1024,2,1],[2,0,2560,1,2],[3,6,256,3,1],[4,2,256,3,2],[5,26,256,1,3],[6,10,2592,1,3],[7,106,832,2,1],[8,42,2592,2,1]];
let cells=0;
function trial(n,e,r,w){
  const saved=new Map();
  function cell(t,x){
    const key=t+','+x;if(saved.has(key))return saved.get(key);
    let value;
    if(t===0)value=x<0?Number((BigInt(n)>>BigInt(-x-1))&1n):x===0?1:x<=12?(e>>>(12-x))&1:0;
    else value=cell(t-1,x-1)^(cell(t-1,x)|cell(t-1,x+1));
    cells++;saved.set(key,value);return value;
  }
  for(let t=0;t<r;t++)assert.equal(cell(t,0),1);
  for(let t=r;t<r+w;t++)assert.equal(cell(t,0),0);
  assert.equal(cell(r+w,0),1);
}
for(const [r,n,e,a,b] of rows){assert.notEqual(a,b);trial(n,0,r,a);trial(n,e,r,b);}
console.log(JSON.stringify({pairs:rows.length,cells,rows},null,2));
