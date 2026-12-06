import assert from 'node:assert/strict';

const F=n=>(n>>1n)^(n|(2n*n));
function bits(j){return j===0?0:j===1?1:Number(j%2===0);}
function cut(n){let j=0;while(Number(n>>BigInt(j)&1n)===bits(j))j++;return j;}
function order(x){assert(x>0n);let d=0;while(!(x&1n)){d++;x>>=1n;}return d;}
function burst(d,q){for(let j=d;j>=0;j--){const b=BigInt(j%2===0);q^=(2n*q+b)|(4n*q+3n*b);}return q;}
let independentIntegers=0,residueClasses=0,residuesTried=0,physicalReplays=0;
for(let i=0;i<262144;i++){
  const n=BigInt(i),fromUpdate=n&1n ? 1 : 2+order(3n*F(n)+1n);
  const signed=3n*n-2n, fromSponsor=1+order(signed<0n?-signed:signed);
  assert.equal(fromUpdate,cut(n)+1);assert.equal(fromSponsor,cut(n)+1);
  independentIntegers++;
}
const sample=[];
for(let d=8;d<=40;d++)for(let k=0;k<=10;k++){
  const size=2**(k+1);let count=0,code;
  for(let q=0;q<size;q++){
    if(cut(burst(d,BigInt(q)))===k){count++;code=q;}
    residuesTried++;
  }
  assert.equal(count,1);residueClasses++;
  for(let e=0;e<3;e++){
    const O=96n,mask=(1n<<O)-1n,right=e===0?0n:e===1?mask:0xac4176a863b3871b406fe12n;
    const base=(((d%2===0?5n:1n)<<BigInt(d))-2n)/3n;
    const n=(BigInt(code+size*(e+1))<<BigInt(d+1))+base;
    let row=(n<<(O+1n))|(1n<<O)|right;
    for(let t=0;t<=d;t++){assert.equal(row>>O&1n,1n);row=F(row);}
    for(let t=0;t<=k;t++){assert.equal(row>>O&1n,0n);row=F(row);}
    assert.equal(row>>O&1n,1n);physicalReplays++;
  }
  if(d===8||d===9)sample.push({black:d+1,white:k+1,code,modulus:size});
}
console.log(JSON.stringify({independentIntegers,residueClasses,residuesTried,physicalReplays,sample},null,2));
