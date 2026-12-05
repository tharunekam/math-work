'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
function census(s, t, minimum, difference) {
  const factorials = [1n], rising = new Map();
  for (let i = 1; i <= Math.max(s, t) + 3; ++i) factorials.push(factorials[i-1]*BigInt(i));
  function moment(d, row) {
    if (!rising.has(d)) rising.set(d,[1n]);
    const weights = rising.get(d);
    while (weights.length < row.length) weights.push(weights.at(-1)*BigInt(d+weights.length-1));
    let total = 0n;
    for (let j=0; j<row.length; ++j) total+=weights[j]*row[j];
    return total;
  }
  function append(row,e) {
    const shift=BigInt(e);
    row.push(row.at(-1)<<shift);
    for (let j=row.length-2; j>=1; --j) row[j]+=row[j-1]<<shift;
  }
  function remove(row,e) {
    const shift=BigInt(e);
    for (let j=1; j<row.length-1; ++j) row[j]-=row[j-1]<<shift;
    assert.equal(row.pop(),row.at(-1)<<shift);
  }
  const valuation=n=>{const v=n<0n?-n:n;return (v&-v).toString(2).length-1};
  function completion(fixed,d,prefix,len,count,last,sum) {
    const row=prefix.slice();
    let value=moment(d,row);
    while(value<fixed && len<count) {
      const e=valuation(fixed-value);
      if (e<=last) return null;
      append(row,e); ++len; last=e; sum+=e;
      value=moment(d,row);
    }
    return value===fixed && len===count ? sum : null;
  }
  const first=Math.log2(minimum);
  const A=[1n,BigInt(minimum)], B=[1n,BigInt(minimum)];
  let nodes=0,highest=0;
  function visit(j,sa,sb) {
    ++nodes; highest=Math.max(highest,j);
    const r=s+1-A.length, q=t+1-B.length;
    if (r===0 || q===0) {
      if(r===0) {
        const sum=completion(moment(1,A),3,B,t-q,t,j,sb);
        assert.ok(sum===null || sa-sum!==difference);
      } else {
        const sum=completion(moment(3,B),1,A,s-r,s,j,sa);
        assert.ok(sum===null || sum-sb!==difference);
      }
      return;
    }
    const a=factorials[r]*moment(r+1,A), b=factorials[q+2]*moment(q+3,B);
    const a1=factorials[r-1]*moment(r,A), b1=factorials[q+1]*moment(q+2,B);
    const k=difference+sb-sa+1, shA=BigInt(Math.max(k,0)), shB=BigInt(Math.max(-k,0));
    const width=(1n<<BigInt(j+2))-1n;
    if (((a*width+4n*a1)<<shA)<((b*width)<<shB) ||
        ((b*width+4n*b1)<<shB)<((a*width)<<shA)) return;
    const delta=moment(1,A)-moment(3,B);
    assert.notEqual(delta,0n);
    const e=valuation(delta);
    if(e<=j) return;
    append(A,e); visit(e,sa+e,sb); remove(A,e);
    append(B,e); visit(e,sa,sb+e); remove(B,e);
    for (let i=j+1;i<e;++i) {
      append(A,i); append(B,i);
      visit(i,sa+i,sb+i);
      remove(A,i); remove(B,i);
    }
  }
  visit(first,first,first);
  return [nodes,highest];
}
const maximum=Number(process.argv[2]||501);
const data=JSON.parse(fs.readFileSync(__dirname+'/fixed-cardinality-'+maximum+'.json','utf8'));
const receipt=__dirname+'/exact-replay-'+maximum+'.jsonl';
const checked=fs.existsSync(receipt)?fs.readFileSync(receipt,'utf8').trim().split('\n').filter(Boolean).map(JSON.parse):[];
let total=0,highest=0;
for (const [index,row] of data.rows.entries()) {
  const [s,t,m,d,expected,expectedHigh]=row;
  if(index<checked.length) {
    assert.deepEqual(checked[index],[s,t,m,d,expected,expectedHigh]);
    total+=expected; highest=Math.max(highest,expectedHigh);
    continue;
  }
  const [nodes,high]=census(s,t,m,d);
  assert.equal(nodes,expected);
  assert.equal(high,expectedHigh);
  fs.appendFileSync(receipt,JSON.stringify([s,t,m,d,nodes,high])+'\n');
  total+=nodes; highest=Math.max(highest,high);
}
assert.equal(total,data.nodes);
assert.equal(highest,data.maximum_exponent_visited);
console.log(JSON.stringify({maximum,cases:data.rows.length,nodes:total,maximum_exponent_visited:highest}));
