import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';

function certifySixthRow(wheel) {
  const target=BigInt(wheel.target_decimal), modulus=BigInt(wheel.modulus_decimal);
  const smallLimit=3000, composite=new Uint8Array(smallLimit+1);
  let smallProduct=1n;
  for (let d=2;d<=smallLimit;d++) {
    if (composite[d]) continue;
    smallProduct*=BigInt(d);
    for (let j=d*d;j<=smallLimit;j+=d) composite[j]=1;
  }
  function gcd(a,b){while(b){const r=a%b;a=b;b=r}return a}
  function power(base,exp,mod){
    let x=BigInt(base),y=1n;
    while(exp>0n){if(exp&1n)y=(y*x)%mod;exp>>=1n;if(exp)x=(x*x)%mod}
    return y;
  }
  const bases=[2,3,5,7,11,13,17,19,23,29,31,37];
  const codes=[],hist={},remaining=[];
  let current=1n,next=2n,index=2;
  while(current+132n<target){
    const p=target-current-132n;
    let code;
    if(p<=2n || p%2n===0n) code="E";
    else {
      const small=gcd(p,smallProduct);
      if(small>1n && small<p) code="S";
      else {
        const wheelFactor=gcd(p,modulus);
        if(wheelFactor>1n && wheelFactor<p) code="W";
        else {
          for(let k=0;k<bases.length;k++){
            const b=BigInt(bases[k]),g=gcd(b,p);
            if((g>1n && g<p) || (g===1n && power(b,p-1n,p)!==1n)){
              code=String.fromCharCode(97+k);break;
            }
          }
          if(code===undefined){code="?";remaining.push(index);}
        }
      }
    }
    codes.push(code);hist[code]=(hist[code]??0)+1;
    [current,next]=[next,current+next];index++;
  }
  return {targetBits:target.toString(2).length,shift:132,catalanIndex:6,initialFibonacciIndex:2,lastFibonacciIndex:index-1,firstIneligibleFibonacciIndex:index,smallPrimeLimit:smallLimit,bases,legend:{E:"residual at most 2 or even",S:"proper common divisor with the small-prime product",W:"proper common divisor with the CRT modulus","a..l":"proper gcd with the selected base or Fermat failure at a unit base, with a=2,b=3, etc.","?":"unresolved"},histogram:hist,unresolved:remaining,codes:codes.join("")};
}

const wheel = JSON.parse(readFileSync(new URL('../../../theory/joint-row-covers/five-shifts/factored/positive-receipt.json', import.meta.url)));
const expected = JSON.parse(readFileSync(new URL('./sixth-row-receipt.json', import.meta.url)));
const actual = certifySixthRow(wheel);
assert.deepEqual(actual, expected);
assert.deepEqual(actual.unresolved, []);
console.log(JSON.stringify({histogram: actual.histogram, lastFibonacciIndex: actual.lastFibonacciIndex}));
