import assert from 'node:assert/strict';

function remainder(value,modulus) {
  while (value && Math.clz32(value)<=Math.clz32(modulus)) {
    value ^= modulus << (Math.clz32(modulus)-Math.clz32(value));
  }
  return value;
}

function multiply(a,b,m) {
  let p=0;
  while (b) {
    if (b&1) p^=a;
    b>>>=1;
    a<<=1;
  }
  return remainder(p,m);
}

function power(a,k,m) {
  let value=1;
  while (k) {
    if (k&1) value=multiply(value,a,m);
    a=multiply(a,a,m);
    k>>>=1;
  }
  return value;
}

function order(a,m) {
  let b=1;
  for (let k=1;k<256;++k) {
    b=multiply(a,b,m);
    if (b===1) return k;
  }
  throw Error('nonunit or unexpected field');
}

function vanishes(f,x,m) {
  let value=0;
  for (let j=31-Math.clz32(f);j>=0;--j)
    value=multiply(value,x,m)^((f>>j)&1);
  return value===0;
}

const small=[0b11,0b111,0b1011,0b1101,0b11111];
const remaining={};
for (let d=1;d<=8;++d) {
  remaining[d]=[];
  for (let f=(1<<d)|1;f<(2<<d);f+=2) {
    let reciprocal=true;
    for (let j=0;j<=d;++j)
      if (((f>>j)&1)!==((f>>(d-j))&1)) reciprocal=false;
    if (reciprocal && small.every(g=>remainder(f,g)!==0)) remaining[d].push(f);
  }
}
assert.deepEqual(remaining[6],[0b1001001]);
for (const d of [1,2,3,4,5,7]) assert.deepEqual(remaining[d],[]);
assert.equal(remaining[8].length,3);

const field=0b100011101;
assert.equal(order(2,field),255);
const ternary=0b1000011;
// X^6+X+1 is primitive over F2; F64 contains the order-nine elements.
assert.equal(order(2,ternary),63);
const traceFamilies={};
for (const [n,m,groupOrder] of [[9,ternary,63],[15,field,255],[17,field,255]]) {
  const polys=new Set();
  let count=0;
  for (let x=1;x<=groupOrder;++x) {
    if (order(x,m)!==n) continue;
    ++count;
    const t=x^power(x,n-1,m);
    const degree=n===9?3:4;
    const list=[];
    for(let f=1<<degree; f<2<<degree; ++f) if(vanishes(f,t,m)) list.push(f);
    assert.equal(list.length,1);
    polys.add(list[0]);
  }
  traceFamilies[n]={roots:count,polys:[...polys].sort((a,b)=>a-b)};
}
assert.deepEqual(traceFamilies[9],{roots:6,polys:[0b1011]});
assert.deepEqual(traceFamilies[15],{roots:8,polys:[0b11001]});
assert.deepEqual(traceFamilies[17],{roots:16,polys:[0b10011,0b11111]});
console.log(JSON.stringify({remaining,traceFamilies},null,2));
