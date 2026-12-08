"use strict";
const assert=require("node:assert/strict");
const {g75,immediateBand}=require("./replay.cjs");
const {namedFromTips}=require("./signed-cofactors.cjs");
const {actualStages,terminalBudget,sparseSep}=require("./two-spare-rows.cjs");
function allAffineAtFloor(bits,end){
  const min=1n<<BigInt(bits-2),r=min+(13313n-min%39936n+39936n)%39936n,T=(1n<<BigInt(end))-1n;
  if(end>bits+7)throw Error("affine coefficient too large");
  const possible=[];
  for(let d=4n;d*r-1n<T;d*=4n)possible.push({a:d,c:1n});
  for(let j=0;j<possible.length;j++){const {a,c}=possible[j];
    for(let m=2n;m*(a*r-c)-1n<T;m*=4n)possible.push({a:m*a,c:m*c+1n});
  }
  return [...new Set(possible.map(x=>String(x.a*r-x.c)))].map(BigInt).sort((a,b)=>a<b?-1:1);
}
function allShapeUpper(low,bits,end,numNamed){
  const floor=1n<<BigInt(bits-2),T=(1n<<BigInt(end))-1n,F=1n<<400n,V=(1n<<163n)-1n,S=(1n<<BigInt(bits))-1n;
  const shapes=allAffineAtFloor(bits,end),rest=32-low.length-1-numNamed,used=shapes.slice(0,rest);
  let n=4194304n,d=4196191n;
  for(const q of [...low.map(BigInt),...used,V]){n*=q+1n;d*=q;}
  n*=(S+1n)**BigInt(numNamed)*(T+1n)**BigInt(rest-used.length)*(F+1n)**5n*(floor*floor+1n);
  d*=S**BigInt(numNamed)*T**BigInt(rest-used.length)*F**5n*floor*floor;
  return {possible:n>=d,shapeCount:shapes.length};
}
function enumerateNames(tips,start,end,depth,last=0n){
  const out=[];
  for(let b=start;b<end;b++)for(const q of namedFromTips(tips,b).candidates){
    if(BigInt(q.q)<=last)continue;
    const next=[...tips.filter(p=>!q.tips.includes(p)),q.q];
    const descendants=depth>1?enumerateNames(next,b,end,depth-1,BigInt(q.q)):[];
    out.push({e:b,...q,descendants});
  }
  return out;
}
function leaves(roots){
  const result=[];
  function walk(a){for(const q of a){result.push(q.q);walk(q.descendants);}}
  walk(roots);return result;
}
function cohort(front,bits,ancestralNames,previousFixed){
  const cap=bits+7,short=front.filter(z=>z.low.length<21),prefixes=new Map();
  for(const z of front)if(z.low.length>=21){const v=z.low.slice(0,21);prefixes.set(v.join(","),v);}
  const labels=new Set([...prefixes.values()].flat()),prefixLabels=labels.size,results=[];
  for(const [i,z]of short.entries()){
    const low=z.low,tips=immediateBand(low,g75,bits).tips,row={i,low,tips};
    for(const x of low)labels.add(x);
    if(low.length===20){
      row.stages=actualStages(low,tips,bits,cap,bits-1);
      if(!row.stages.end)row.binary=true;
      row.end=row.stages.end??cap;
      row.first=enumerateNames(tips,bits,row.end,1);
    }else if(low.length===19){
      row.end=cap;row.noName=terminalBudget(low,bits,cap,()=>true,true);
      row.twoSpare=row.noName.possible;
      row.singlePossible=terminalBudget(low,bits,cap,d=>d===4n).possible;
      row.first=enumerateNames(tips,bits,row.end,2);
      for(const q of row.first){
        const add=[...low,q.q],avail=[...tips.filter(x=>!q.tips.includes(x)),q.q];
        if(terminalBudget(add,bits,cap,()=>true).possible){
          q.stages=actualStages(add,avail,bits,cap,bits-1);
          if(!q.stages.end)q.binary=true;
        }
      }
    }else{
      assert(low.length<=18);
      const maxNames=20-low.length;
      for(let e=bits+1;e<=cap;e++){
        const bounds=Array.from({length:maxNames+1},(_,k)=>allShapeUpper(low,bits,e,k));
        if(bounds.every(x=>!x.possible)){row.end=e;row.allShapes=bounds;break;}
      }
      if(!row.end){
        assert.equal(low.length,18);
        row.end=cap;row.zero=allShapeUpper(low,bits,cap,0);
        row.threeSpare=row.zero.possible;
        if(row.threeSpare)row.singlePossible=terminalBudget(low,bits,cap,d=>d===4n).possible;
        row.first=enumerateNames(tips,bits,cap,3);
        for(const q of row.first){
          const low19=[...low,q.q],t19=[...tips.filter(t=>!q.tips.includes(t)),q.q];
          q.noFurther=terminalBudget(low19,bits,cap,()=>true,true);
          q.twoSpare=q.noFurther.possible;
          if(q.twoSpare)q.singlePossible=terminalBudget(low19,bits,cap,d=>d===4n).possible;
          for(const u of q.descendants){
            const low20=[...low19,u.q],t20=[...t19.filter(t=>!u.tips.includes(t)),u.q];
            if(terminalBudget(low20,bits,cap,()=>true).possible){
              u.stages=actualStages(low20,t20,bits,cap,bits-1);
              if(!u.stages.end)u.binary=true;
            }
          }
        }
      }else row.first=enumerateNames(tips,bits,row.end,maxNames+1);
    }
    for(const q of leaves(row.first))labels.add(q);
    results.push(row);
  }
  return {bits,rStrictUpper:String(1n<<BigInt(bits-2)),front:front.length,prefixCount:prefixes.size,prefixLabels,
    totalLabels:labels.size,rows:results,separation:sparseSep(labels,ancestralNames,previousFixed)};
}

module.exports={cohort,enumerateNames,allShapeUpper};
