import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {geometricRows} from '../../forest/compress_duals.mjs';
import {verifyDomain} from './enumerate.mjs';

const rows=geometricRows(undefined,42);
const domain=verifyDomain();
function checkTree(tree,on,off){
  if(tree[0]==='s'){
    const [,i,a,b]=tree;
    assert.ok(Number.isInteger(i)&&42<=i&&i<84&&!on.has(i)&&!off.has(i));
    return checkTree(a,new Set([...on,i]),off)+checkTree(b,on,new Set([...off,i]));
  }
  const [den,weighted]=tree,coeff=Array(84).fill(0);let cost=0;
  assert.ok(Number.isSafeInteger(den)&&den>=0);
  for(const [i,k] of weighted){
    assert.ok(Number.isInteger(i)&&i>=0&&i<rows.length&&Number.isSafeInteger(k)&&k>0);
    cost+=rows[i].capacity*k;
    for(const j of rows[i].points)coeff[j]+=k;
  }
  let surplus=0;
  for(let i=0;i<84;i++){
    if(!off.has(i))cost+=Math.max(0,den-coeff[i]);
    if(on.has(i))surplus+=Math.max(0,coeff[i]-den);
  }
  assert.ok(Number.isSafeInteger(cost+surplus+41*den)&&cost<41*den+surplus);
  return 1;
}
for(const [file,values] of [['population22.jsonl',domain.filter(([,k])=>k===22)],
    ['sample21.jsonl',domain.filter(([,k])=>k===21).filter((_,i)=>i%619===0)]]){
  const text=readFileSync(new URL(file,import.meta.url),'utf8').trim().split('\n');
  assert.equal(text.length,values.length);let leaves=0;
  text.forEach((line,i)=>{
    const [w,t]=JSON.parse(line);assert.equal(w,values[i][0]);
    const on=new Set(),off=new Set();
    for(let j=0;j<42;j++)(Math.floor(w/2**j)%2?on:off).add(j);
    leaves+=checkTree(t,on,off);
  });
  console.log(JSON.stringify({file,upper:40,half:42,cases:values.length,leaves}));
}
