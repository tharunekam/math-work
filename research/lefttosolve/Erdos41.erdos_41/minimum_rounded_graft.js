'use strict';
const {analyze,isBh} = require('./exact_rounded_graft.js');

function floorRatio(a,b){return a>=0n?a/b:-((-a+b-1n)/b);}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function tagsOf(seed,h,shift){
  const tags=[];
  function fill(k,i,left,sum){
    if(!left){tags.push([BigInt(k),sum]);return;}
    for(let j=i;j<seed.length;j++)fill(k,j,left-1,sum+seed[j]);
  }
  for(let k=1;k<=h;k++)fill(k,0,h-k,BigInt(k)*shift);
  return tags;
}
function accepts(tags,p,q){
  for(const [k,s] of tags)for(const [l,t] of tags){
    const e=q*(s-t);
    const lo=-floorRatio(l*(q-1n)+e,p);
    const hi=floorRatio(k*(q-1n)-e,p);
    if(lo<=hi&&(lo!==0n||hi!==0n))return false;
  }
  return true;
}
function minimum(seed,h){
  seed=seed.map(BigInt);
  if(!seed.length||!Number.isSafeInteger(h)||h<2||seed.some((x,i)=>x<0n||(i&&x<=seed[i-1]))||!isBh(seed,h))throw Error('invalid input');
  const shift=BigInt(h+1)*(seed.at(-1)+1n),tags=tagsOf(seed,h,shift);
  const K=BigInt(tags.filter(([k])=>k===1n).length);
  let smallest=tags[0][1],largest=smallest;
  for(const [,s]of tags){if(s<smallest)smallest=s;if(s>largest)largest=s;}
  const D=largest-smallest,U=D+BigInt(h)+1n;
  const maxQ=(U-1n)/K||1n;
  let pbest=U,qbest=1n,checks=0;
  let integer=U;
  for(let q=1n;q<=maxQ;q++){
    for(let p=q*K;p*qbest<pbest*q&&p<=2n*U;p++) {
      if(gcd(p,q)!==1n)continue;
      checks++;
      if(accepts(tags,p,q)){
        pbest=p;qbest=q;if(q===1n)integer=p;
        break;
      }
    }
  }
  if(!analyze(seed,h,pbest,qbest).safe)throw Error('independent constructor disagreed');
  return {seed,h,shift,K,D,max_denominator:maxQ,maximum_numerator:2n*U,
          best_numerator:pbest,best_denominator:qbest,least_safe_integer:integer,
          distinct_smaller_or_improving_slopes_tested:checks};
}
if(typeof module!=='undefined'&&require.main===module){
  const [h,seed]=process.argv.slice(2);
  if(!seed)throw Error('usage: node minimum_rounded_graft.js order comma-separated-seed');
  console.log(JSON.stringify(minimum(seed.split(','),+h),(_k,x)=>typeof x==='bigint'?String(x):x,2));
}
if(typeof module!=='undefined')module.exports={minimum};
