import assert from 'node:assert/strict';

const fib = [0, 1];
for (let i = 2; i <= 16; ++i) fib.push(fib[i-2] + fib[i-1]);
const shifts = new Set();
for (let s = 2; s <= 16; ++s) {
  for (let t = 2; t <= 8; ++t) {
    if (fib[s] % 2 || fib[t] % 2) shifts.add(fib[s] + fib[t] ** 2);
  }
}
const starts = [...shifts].filter(h => [1,2,3].every(d => shifts.has(h+d))).sort((a,b) => a-b);
assert.deepEqual(starts, [2,3,4,9,25,169,441]);
function period(m) {
  const values=[];
  let a=0, b=1;
  do {
    values.push(a);
    [a,b]=[b,(a+b)%m];
  } while (a!==0 || b!==1);
  return values;
}
const conditions = [
  [3, 8, t => t%4!==0, 1],
  [7, 16, t => t%8===0, 0],
  [23, 48, t => t%24===4 || t%24===20, 9]
];
for (const [m, expected, test, residue] of conditions) {
  const orbit=period(m);
  assert.equal(orbit.length, expected);
  for (let t=0;t<orbit.length;++t) if (test(t)) assert.equal(orbit[t]**2%m,residue);
}
const orbit19=period(19);
assert.equal(orbit19.length,18);
assert.deepEqual(orbit19.flatMap((v,t) => v===0?[t]:[]),[0]);
for (const [q,bad] of [[19,15],[7,5]]) {
  assert.ok(Array.from({length:q},(_,j)=>j*j%q).every(v => v!==bad));
}
assert.deepEqual([2,3,7,19,23].map(q => 6748%q),[0,1,0,3,9]);
assert.equal(18354,2*3*7*19*23);
console.log(JSON.stringify({rectangleStarts:starts, modulus:18354, residue:6748, periods:[8,16,18,48]}));
