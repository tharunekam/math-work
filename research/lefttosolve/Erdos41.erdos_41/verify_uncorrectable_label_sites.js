"use strict";

function isB3(row){
  const seen=new Set();
  for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){
    const sum=row[i]+row[j]+row[k];
    if(seen.has(sum))return false;
    seen.add(sum);
  }
  return true;
}
function canShift(source,target,radius){
  let i=0;
  for(const v of target){
    while(i<source.length&&source[i]<v-radius)i++;
    if(i===source.length||source[i]>v+radius)return false;
    i++;
  }
  return true;
}
function bruteCanShift(source,target,radius){
  function assign(j,used){
    if(j===target.length)return true;
    for(let i=0;i<source.length;i++){
      if(!(used&(1<<i))&&Math.abs(source[i]-target[j])<=radius&&assign(j+1,used|(1<<i)))return true;
    }
    return false;
  }
  return assign(0,0);
}
function run(){
  const sites=[1,3,4,7,9,12,25,42], den=5n**BigInt(sites.length), ans=[];
  for(const radius of [0,1,2]){
    const targets=Array.from({length:6},()=>[]);
    function visit(s,next){
      if(s.length)targets[s.length].push(s);
      if(s.length===5)return;
      for(let x=next;x<=42+radius;x++){
        const v=[...s,x];
        if(isB3(v))visit(v,x+1);
      }
    }
    visit([],1-radius);
    const probs=Array(6).fill(0n);
    let matchChecks=0;
    for(let mask=0;mask<1<<sites.length;mask++){
      const active=sites.filter((v,i)=>mask&(1<<i)), weight=4n**BigInt(sites.length-active.length);
      for(let k=1;k<=5;k++){
        const existed=active.length>=k&&targets[k].some(t=>canShift(active,t,radius));
        if(existed)probs[k]+=weight;
        for(let q=0;q<Math.min(5,targets[k].length);q++){
          const t=targets[k][(13*mask+17*q)%targets[k].length];
          if(canShift(active,t,radius)!==bruteCanShift(active,t,radius))throw Error("matching criterion");
          matchChecks++;
        }
      }
    }
    for(let k=1;k<=5;k++){
      const upper=BigInt(targets[k].length)*BigInt(2*radius+1)**BigInt(k)*den;
      if(probs[k]*5n**BigInt(k)>upper)throw Error("candidate union bound");
    }
    ans.push({radius,target_counts:targets.slice(1).map(x=>x.length),exact_event_numerators:probs.slice(1).map(String),event_denominator:String(den),injective_matching_comparisons:matchChecks});
  }
  return {law:"each of eight lattice sites independently included with probability 1/5",tests:ans};
}
console.log(JSON.stringify(run(),null,2));
