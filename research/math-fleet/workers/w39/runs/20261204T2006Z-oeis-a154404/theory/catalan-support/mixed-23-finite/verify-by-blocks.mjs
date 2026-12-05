import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
function checkMixedByExponentBlocks(){
 const depth=17, tested=64, base=3**depth, period=2*3**(depth-1), limit=2*3**20, hi=3n**BigInt(tested);
 const radix=3**6, ok=new Uint8Array(radix);
 for(let x=0;x<radix;x++){let y=x;ok[x]=1;while(y>0){if(y%3===2){ok[x]=0;break}y=Math.floor(y/3)}}
 function unitSmall(x){while(x>0){if(!ok[x%radix])return false;x=Math.floor(x/radix)}return true}
 function pow2(e){let x=2n,y=1n;while(e>0){if(e%2)y=y*x%hi;e=Math.floor(e/2);x=x*x%hi}return y}
 const B=BigInt(radix),step=pow2(period), low=BigInt(base),exact=[],unknown=[];
 let x=1,lowCount=0,testedCount=0;
 for(let e=1;e<=period;e++){
   x=x*2;if(x>=base)x-=base;
   if(!unitSmall(x-1))continue;
   lowCount++;
   let y=pow2(e);
   for(let k=e;k<=limit;k+=period,y=y*step%hi){
     testedCount++;
     let digits=(y-1n)/low;
     while(digits>0n && ok[Number(digits%B)])digits/=B;
     if(digits!==0n)continue;
     if(k>tested*2 || (1n<<BigInt(k))>hi)unknown.push(k);else exact.push(k);
   }
 }
 if(lowCount!==2**depth||testedCount!==lowCount*limit/period)throw Error("incomplete survivor blocks");
 exact.sort((a,b)=>a-b);
 return {period,lowCount,testedCount,exponentUpper:limit,maxTernaryDigitsTested:tested,exceptionalExponents:exact,unresolved:unknown};
}
const expected = JSON.parse(readFileSync(new URL('./block-receipt.json', import.meta.url)));
const actual = checkMixedByExponentBlocks();
assert.deepEqual(actual, expected);
console.log(JSON.stringify({exponents: actual.exceptionalExponents, unresolved: actual.unresolved.length}));
