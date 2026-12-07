#!/usr/bin/env node
// The fixed equation uses N=24*8782. All modular powers below are within
// Number's exact integer range for the two small exceptional primes.
const N=210768;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function small(p){
  let checked=0,minimum=Infinity;
  const distribution={};
  for(let u=0;u<p;u++)for(let v=0;v<p;v++){
    const a=(u**3+v**3)%p,b=(u+v)%p;
    if(!b)continue;
    let smooth=0;
    for(let x=0;x<p;x++)for(let y=0;y<p;y++){
      const F=a*x**3-y**3-b*x+y-N;
      if(F%p===0&&((3*a*x*x-b)%p!==0||(-3*y*y+1)%p!==0))smooth++;
    }
    if(!smooth)throw Error("missing affine point");
    distribution[smooth]=(distribution[smooth]||0)+1;
    checked++;minimum=Math.min(minimum,smooth);
  }
  return {p,checked,minimum,distribution};
}
function census(limit){
  if(!Number.isInteger(limit)||limit<1||limit>2000)throw Error("limit must be in 1..2000");
  const size=2*limit, integral=Array(size+1).fill(false),rational=Array(size+1).fill(0);
  for(let p=2;p<=size;p++){
    let prime=true;for(let d=2;d*d<=p;d++)if(p%d===0){prime=false;break;}
    if(!prime)continue;
    let hasRoot=false;
    for(let z=0;z<p;z++)if((z*z%p*z-z-N)%p===0){hasRoot=true;break;}
    if(hasRoot)continue;
    for(let s=p;s<=size;s+=p){
      let t=s,e=0;while(t%p===0){e++;t/=p;}
      integral[s]=true;
      if(!rational[s]&&e%3)rational[s]=e;
    }
  }
  let total=0,noRational=0,noIntegral=0;
  const byExponent={},examplesIntegralOnly=[];
  for(let v=1;v<=limit;v+=2)for(let u=1;u<=v;u+=2){
    if(gcd(u,v)!==1)continue;
    total++;const s=u+v,e=rational[s];
    if(integral[s])noIntegral++;
    if(e){noRational++;byExponent[e]=(byExponent[e]||0)+1;}
    else if(integral[s]&&examplesIntegralOnly.length<15)examplesIntegralOnly.push([u,v,s]);
  }
  return {limit,total,noRational,noIntegral,byExponent,examplesIntegralOnly};
}
const limits=process.argv.length>2?process.argv.slice(2).map(Number):[101,501,1001];
console.log(JSON.stringify({small:[5,7].map(small),census:limits.map(census)},null,2));
