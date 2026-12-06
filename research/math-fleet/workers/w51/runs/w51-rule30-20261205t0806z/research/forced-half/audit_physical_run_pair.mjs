import assert from 'node:assert/strict';

const O=96n,mask=(1n<<O)-1n;
const F=n=>(n>>1n)^(n|(n<<1n));
const bit=(row,pos)=>Number((row>>(O-BigInt(pos)))&1n);
function order(x){assert(x>0n);let d=0;while(!(x&1n)){d++;x>>=1n;}return d;}
function burst(d,q){for(let j=d;j>=0;j--){const b=BigInt(j%2===0);q^=(2n*q+b)|(4n*q+3n*b);}return q;}
let cases=0,steps=0,one=0,more=0,longest=0;
for(let d=8;d<=30;d++)for(let q=0;q<=127;q++){
  const base=(((d%2===0?5n:1n)<<BigInt(d))-2n)/3n;
  const n=(BigInt(q)<<BigInt(d+1))+base;
  const released=burst(d,BigInt(q));
  const white=released&1n?1:2+order(3n*F(released)+1n);
  assert(d+1+white<Number(O));
  for(let experiment=0;experiment<25;experiment++){
    const right=experiment===0?0n:experiment===1?mask:
      (0x9e3779b97f4a7c15n**BigInt(experiment+1)+BigInt(7919*experiment))&mask;
    let row=(n<<(O+1n))|(1n<<O)|right;
    for(let j=0;j<=d;j++){assert.equal(bit(row,0),1);row=F(row);steps++;}
    assert.equal(row>>(O+1n),released);
    assert.equal(bit(row,1),0);assert.equal(bit(row,2),1);
    for(let j=0;j<white;j++){assert.equal(bit(row,0),0);row=F(row);steps++;}
    assert.equal(bit(row,0),1);
    cases++;if(white===1)one++;else more++;longest=Math.max(longest,white);
  }
}
console.log(JSON.stringify({cases,steps,one,more,longest},null,2));
