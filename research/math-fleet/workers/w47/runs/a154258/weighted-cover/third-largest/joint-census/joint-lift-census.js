#!/usr/bin/env node
"use strict";

function gcd(a,b) {
  while (b) [a,b] = [b,a%b];
  return a;
}
function lcm(a,b) { return a/gcd(a,b)*b; }

function survives(b, xs) {
  const k=xs.length, M=xs.reduce(lcm,1), lim=(1<<k)-1;
  const joint = new Array(lim+1);
  joint[0]=1;
  for(let mask=0; mask<lim; mask++){
    if(mask){
      const bit=mask & -mask;
      joint[mask]=lcm(joint[mask-bit],xs[31-Math.clz32(bit)]);
    }
    let sum=0;
    for(let i=0;i<k;i++){
      if (!(mask&(1<<i))) sum+=b*(M/(xs[i]/gcd(joint[mask],xs[i])));
    }
    if(sum<M) return false;
  }
  return true;
}

// Preserve the smallest original normalized period r. Full-fiber capacity
// implies r<=b*k. The k-1 remaining periods become u_i=x_i/gcd(x_i,r).
// Any further preservation is identical in this normalized subsystem.
// Conversely x_i=u_i*d, d|r, gcd(u_i,r/d)=1 exhausts the lifts of u_i.
function extend(b, old, k) {
  const seen=new Map(), valid=[];
  let lifts=0;
  for(let r=1;r<=b*k;r++){
    const divisors=[];
    for(let d=1;d<=r;d++) if(r%d===0) divisors.push(d);
    const liftCache=new Map();
    function choices(u){
      if(!liftCache.has(u)) liftCache.set(u,divisors.filter(d=>gcd(u,r/d)===1&&u*d>=r).map(d=>u*d));
      return liftCache.get(u);
    }
    for(const small of old){
      const lists=small.map(choices);
      if(lists.some(xs=>!xs.length)) continue;
      const xs=[r];
      function visit(i){
        if(i<lists.length){
          for(const p of lists[i]) {
            if(i>0&&small[i]===small[i-1]&&p<xs[i])continue;
            xs.push(p); visit(i+1); xs.pop();
          }
          return;
        }
        lifts++;
        const sorted=xs.slice().sort((a,b)=>a-b), key=sorted.join(",");
        if(seen.has(key)) return;
        seen.set(key,true);
        if(survives(b,sorted)) valid.push(sorted);
      }
      visit(0);
    }
  }
  valid.sort((a,b)=>{for(let i=0;i<k;i++)if(a[i]!==b[i])return a[i]-b[i];return 0});
  const histogram={};
  let largest=0,largestIndividual=0;
  for(const xs of valid){
    const M=xs.reduce(lcm,1);
    histogram[M]=(histogram[M]||0)+1;
    largest=Math.max(largest,M);
    largestIndividual=Math.max(largestIndividual,xs[k-1]);
  }
  return {b,k,gross_lifts:lifts,distinct_lifts:seen.size,survivors:valid.length,
    joint_count:Object.keys(histogram).length,maximum_joint:largest,
    maximum_individual:largestIndividual,maximal:valid.filter(xs=>xs.reduce(lcm,1)===largest),
    histogram,tuples:valid};
}
if(typeof require === "function" && require.main===module){
  const k=Number(process.argv[2]);
  if(!Number.isInteger(k)||k<1||k>6)throw Error("Use k between 1 and 6 inclusive");
  let old=[[]], res;
  for(let i=1;i<=k;i++){res=extend(2,old,i);old=res.tuples;}
  process.stdout.write(JSON.stringify(res)+"\n");
}
