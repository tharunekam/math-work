"use strict";
const {tangent,columnWeights}=require("./four-block-certificate");
const U=1n<<70n;
function ceiling(a,b){return (a+b-1n)/b;}
function logMantissa(num,den){
  // num/den in [1,2]. log(x)=2*atanh((x-1)/(x+1)).
  const t=num-den,d=num+den;
  let low=t*U/d,high=ceiling(t*U,d);
  const low2=low*low/U,high2=ceiling(high*high,U);
  let lo=0n,hi=0n;
  for(let k=1n;k<=81n;k+=2n){
    lo+=low/k; hi+=ceiling(high,k);
    low=low*low2/U;high=ceiling(high*high2,U);
  }
  // For x<=2 the unscaled remainder after degree 81 is
  // at most 2*(1/3)^83/(83*(1-1/9)) < 1/U.
  return [2n*lo,2n*hi+1n];
}
const log2=logMantissa(2n,1n);
const smallLogCache=new Map();
function logBounds(num,den){
  if(num<=0n||den<=0n)throw Error("positive log inputs");
  if(num>16777215n||den>16777215n)return calculateLogBounds(num,den);
  const key=Number(num)*16777216+Number(den);
  let value=smallLogCache.get(key);
  if(value===undefined){value=calculateLogBounds(num,den);smallLogCache.set(key,value);}
  return value;
}
function calculateLogBounds(num,den){
  if(num<=0n||den<=0n)throw Error("positive log inputs");
  if(num<den){let [lo,hi]=logBounds(den,num);return [-hi,-lo];}
  let k=BigInt(num.toString(2).length-den.toString(2).length);
  if(num<(den<<k))k--;
  const [lo,hi]=logMantissa(num,den<<k);
  return [lo+k*log2[0],hi+k*log2[1]];
}
function makeTangent(profile,groups,natural,weights=columnWeights(profile)){
  const q=tangent(profile,weights,groups,natural);
  if(q.status!=="bound")return null;
  const n=profile.length,slopes=[0n],logs=[0n];let base=logBounds(...q.base)[0];
  for(let d=1;d<n;d++){
    const [a,b]=q.contributions[d];
    slopes.push(a*U/b);logs.push(logBounds(BigInt(d),1n)[0]);
    base-=ceiling(a*logBounds(BigInt(profile[d]),1n)[1],b);
  }
  const order=Array.from({length:n-1},(_,i)=>i+1).sort((a,b)=>slopes[a]===slopes[b]?a-b:slopes[a]>slopes[b]?-1:1);
  function lower(placed){
    if(placed.length!==n||placed[0]!==0||placed.some(x=>!Number.isInteger(x)||x<0||x>=n))throw Error("invalid partial permutation");
    const assigned=placed.filter(Boolean),values=new Set(assigned),free=[];
    if(values.size!==assigned.length)throw Error("repeated assigned value");for(let i=1;i<n;i++)if(!values.has(i))free.push(i);
    let result=base*U,position=0;
    for(const d of order)result+=slopes[d]*logs[placed[d]||free[position++]];
    return result;
  }
  return {lower,scale:U*U};
}
module.exports={makeTangent,logBounds};
