"use strict";
// node unrestricted_min_ap_59.js. Input coordinates may be arbitrary integers.
const primes=Array.from({length:58},(_,i)=>i+2).filter(n=>{
  for(let d=2;d*d<=n;d++)if(n%d===0)return false;
  return true;
});
function check(ok,msg){if(!ok)throw Error(msg);}
check(primes.length===17&&primes[16]===59,"prime list");
function canonical(points){
  const a=[...points].sort((u,v)=>u-v),lo=a[0];
  for(let i=0;i<a.length;i++)a[i]-=lo;
  const hi=a[a.length-1],b=a.map(v=>hi-v).reverse();
  for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]<b[i]?a:b;
  return a;
}
function contained(scale,a){
  const set=new Set(a),rows=[];
  for(const p of primes){
    const len=Math.floor(scale/p);
    if(len>a.length)continue;
    for(const start of a){
      let j=1;
      while(j<len&&set.has(start+j*p))j++;
      if(j===len){rows.push([p,start]);break;}
    }
  }
  return rows;
}
function solve(scale,k){
  const cap=k-1;
  const rows=primes.map(p=>[p,Math.floor(scale/p)]);
  check(rows.every(r=>r[1]>=1),"positive lengths");
  check(rows.filter(r=>r[1]===1).map(r=>r[0]).join()==="59","singletons");
  if(k<=1)return {k,seedPrimes:[],states:0,extensions:0,witness:null};
  const expandable=rows.filter(([p,n])=>n>=2&&n<=cap);
  const seedPrimes=[], seen=new Set();
  let extensions=0;
  function visit(a){
    const key=a.join(",");
    if(seen.has(key))return null;
    seen.add(key);
    // Every state is connected by edges of length at most 59.
    check(a[0]===0&&a[a.length-1]<=59*(a.length-1),"coordinate bound");
    const supported=contained(scale,a);
    if(supported.length>=k)return {points:a,rows:supported.slice(0,k)};
    if(a.length===cap)return null;
    for(const [p,len] of expandable)for(const y of a)for(let i=0;i<len;i++){
      const start=y-i*p, u=new Set(a);
      for(let j=0;j<len;j++)u.add(start+j*p);
      if(u.size===a.length||u.size>cap)continue;
      extensions++;
      const result=visit(canonical(u));
      if(result!==null)return result;
    }
    return null;
  }
  let witness=null;
  // At most k-1 primes exceed primes[17-k]; some selected row is a legal seed.
  for(const [p,len] of expandable){
    if(p>primes[primes.length-k])continue;
    seedPrimes.push(p);
    witness=visit(Array.from({length:len},(_,j)=>j*p));
    if(witness!==null)break;
  }
  if(witness!==null){
    const set=new Set(witness.points);
    check(witness.rows.length===k&&new Set(witness.rows.map(z=>z[0])).size===k,"distinct rows");
    check(set.size<k,"Hall deficiency");
    for(const [p,start] of witness.rows){
      check(primes.includes(p),"valid prime");
      for(let j=0;j<Math.floor(scale/p);j++)check(set.has(start+j*p),"eligible point");
    }
  }
  return {k,seedPrimes,states:seen.size,extensions,witness};
}
const cases=Array.from({length:18},(_,k)=>solve(111,k));
check(cases.every(c=>c.witness===null),"unrestricted Hall property at 111");
const lower=solve(110,6);
check(lower.witness!==null,"explicit deficiency at 110");
console.log(JSON.stringify({scale:111,primes,cases,lower:{scale:110,...lower}},null,2));
