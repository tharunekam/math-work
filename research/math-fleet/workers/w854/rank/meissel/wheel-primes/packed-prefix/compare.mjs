import assert from "node:assert/strict";
import {execFileSync} from "node:child_process";
const ref="1cfc527b6273d13b82348f9ed8f52cae0c44006f";
const path="research/math-fleet/workers/w854/rank/meissel/wheel-primes/SmallWheel.lean";
const wheel=execFileSync("git",["show",ref+":"+path],{encoding:"utf8"});
const packets=wheel.split("\n").find(s=>s.startsWith("private def packet")).match(/0x[0-9a-f]+/g).map(BigInt);
const table=BigInt(wheel.match(/def popByte \(word : Nat\) : Nat :=\s*\((0x[\da-f]+) >>>/)[1]);
assert.equal(packets.length,93);
const ones=(1n<<128n)-1n,m1=ones/3n,m2=ones/5n,m4=ones/17n;
function byteLoop(word,len){
  let sum=0n;
  for(let i=0;i<Math.floor(len/8);i++){
    sum+=(table>>(4n*(word%256n)))%16n;
    word>>=8n;
  }
  return sum+(table>>(4n*(word%(1n<<BigInt(len%8)))))%16n;
}
function packed(word,len){
  let z=word%(1n<<BigInt(len));
  z=(z&m1)+((z>>1n)&m1);
  z=(z&m2)+((z>>2n)&m2);
  z=(z&m4)+((z>>4n)&m4);
  return z%255n;
}
let comparisons=0,sum=0n;
for(let i=0;i<1488;i++){
  const word=packets[i>>4]>>BigInt(128*(i%16));
  let independent=0n;
  for(let len=0;len<=128;len++){
    const got=packed(word,len);
    assert.equal(got,independent);
    assert.equal(got,byteLoop(word,len));
    comparisons++;sum+=got;
    independent+=(word>>BigInt(len))&1n;
  }
}
console.log(JSON.stringify({checks:comparisons,sum:sum.toString(),words:1488,source:ref}));
