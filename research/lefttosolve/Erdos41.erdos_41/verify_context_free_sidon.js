'use strict';
// Run with node verify_context_free_sidon.js. All checks use exact integer arithmetic.
function check(test, message) { if (!test) throw Error(message); }
function det(a,b,c) {
  return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
       + a[2]*(b[0]*c[1]-b[1]*c[0]);
}
const cases = [
  ['AABBCC', [0,1],   [2,3,4,5], []],
  ['AABCCB', [0,1],   [2,3,4,5], []],
  ['ABBACC', [1,2,3], [0,4,5],   []],
  ['ABBCCA', [0,1,5], [3,4,5],   [2]],
  ['ABCCBA', [0,1,5], [2,3,4],   []],
];
let geometries=0, rankThree=0;
for (const [word,I,J,R] of cases) {
  check(new Set([...I,...J,...R]).size===6,'uncovered suffix');
  const axis=Array.from(word,c=>'ABC'.indexOf(c));
  for (let mask=0;mask<4**6;mask++) {
    const w=axis.map((_,i)=>Math.floor(mask/4**i)%4);
    const rows=axis.map((_,i)=>[0,1,2].map(q=>w.reduce((s,v,j)=>s+(j>=i&&axis[j]===q?v:0),0)));
    const rank3=(indices)=>indices.some(a=>indices.some(b=>indices.some(c=>det(rows[a],rows[b],rows[c])!==0)));
    check(!rank3(I) && !rank3(J),'nonplanar subset '+word);
    if (rank3([0,1,2,3,4,5])) rankThree++;
    geometries++;
  }
}
const row=[];
for(let i=0;i<=8;i++) for(let j=0;j<=8;j++){
  const e=[4*(3*i+4*j)+3,4*(i+4*j)+2,4*(i+j)+1,4*i];
  const v=e.reduce((s,k)=>s+4n**BigInt(k),0n);
  const word='1'+'0'.repeat(8*i)+'1'+'0'.repeat(12*j)+'1'+'0'.repeat(4*j)+'1'+'0'.repeat(4*i);
  check(v.toString(4)===word,'grammar/exponent mismatch');
  row.push(v);
}
const sums=new Set();
for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){
  const v=row[i]+row[j]+row[k];
  check(!sums.has(v),'nonunique ordinary triple');
  sums.add(v);
}
function subsetWithZero(max,size) {
  const out=[];
  function visit(first,a) {
    if(a.length===size){out.push(a);return;}
    for(let i=first;i<=max;i++)visit(i+1,[...a,i]);
  }
  visit(1,[0]);return out;
}
function weak(a){
  const fibres=new Map();
  for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let k=j+1;k<a.length;k++){
    const value=a[i]+a[j]+a[k], mask=(1<<i)|(1<<j)|(1<<k);
    const old=fibres.get(value)||[];
    if(old.some(x=>(x&mask)===0))return false;
    old.push(mask);fibres.set(value,old);
  }
  return true;
}
let sumsets=0, weakSumsets=0;
const levels=[3,4].map(n=>subsetWithZero(12,n));
for(const left of levels)for(const right of levels)for(const b of left)for(const c of right){
  const a=[...new Set(b.flatMap(x=>c.map(y=>x+y)))].sort((x,y)=>x-y);
  const good=weak(a), d=a[1], shortAP=a.length<=6&&a.every((x,i)=>x===d*i);
  check(good===shortAP,'sumset classification mismatch');
  sumsets++;weakSumsets+=Number(good);
}
console.log(JSON.stringify({geometries,rankThree,ordinarySites:row.length,ordinaryTriples:sums.size,
                           sumsets,weakSumsets},null,2));
