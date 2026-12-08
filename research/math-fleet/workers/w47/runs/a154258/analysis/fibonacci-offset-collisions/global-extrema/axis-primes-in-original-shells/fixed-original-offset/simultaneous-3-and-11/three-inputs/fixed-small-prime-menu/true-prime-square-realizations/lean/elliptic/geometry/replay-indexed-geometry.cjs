"use strict";
const fs = require("node:fs");
const path = require("node:path");
const data = JSON.parse(fs.readFileSync(path.join(__dirname,"six-owner.json"),"utf8"));
const m = 100950842443807142609638698689581786951n, C=m*m, high=C+27n;
const S = 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910n;
const f=[0n,1n];
while(f.length<368) f.push(f.at(-1)+f.at(-2));
function gcd(x,y){while(y!==0n) [x,y]=[y,x%y];return x;}
function pow(x,e,n){let r=1n;while(e>0n){if(e%2n)r=r*x%n;x=x*x%n;e/=2n;}return r;}
const words=data.chunks.map(BigInt),primes=data.P.map(BigInt),a=data.A.map(BigInt),b=data.B.map(BigInt);
const cache=new Map();
function owner(n){
  if(cache.has(n))return cache.get(n);
  let code=0;
  for(let j=0;j<3;j++){
    const k=j*data.M+Number(((n%primes[j])*a[j]+b[j])%primes[j]%BigInt(data.M));
    code^=Number((words[k>>8]>>BigInt(2*(k&255)))&3n);
  }
  cache.set(n,code);
  return code;
}
const negatives=new Map();
const stats={finite_indexed_rows:0,assigned_input_without_primality_test:0,square:0,proper_gcd:0,fermat:0,distinct_negative:0,finite_indexed_axis_values:0};
for(let i=2;i<366;i++)for(let j=2;j<184;j++)for(const [h,code]of [[3,1],[11,2],[27,3]]){
  const p=C+BigInt(h)-f[i]-f[j]**2n;
  if(p<=2n||p%2n!==1n)continue;
  stats.finite_indexed_rows++;
  if(owner(p)===code){stats.assigned_input_without_primality_test++;continue;}
  if(p===C){stats.square++;continue;}
  if(!negatives.has(p)){
    const g=gcd(S,p);
    if(g>1n&&g<p)negatives.set(p,"proper_gcd");
    else if(pow(2n,p-1n,p)!==1n)negatives.set(p,"fermat");
    else throw Error("unclassified residual "+p);
  }
  stats[negatives.get(p)]++;
}
for(let i=2;i<368;i++)for(let j=i+1;j<368;j++)
  for(const delta of[f[j]-f[i],f[j]**2n-f[i]**2n])
    for(const p of[C+delta,C-delta]){
      if(p<3n||p>high||p%2n!==1n)continue;
      stats.finite_indexed_axis_values++;
      if(owner(p)!==0)throw Error("unrejected axis");
    }
stats.distinct_negative=negatives.size;
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,"independent-index-replay.json"),"utf8"));
for(const [key,value]of Object.entries(stats))if(expected[key]!==value)throw Error("count "+key);
console.log(JSON.stringify(stats));
