"use strict";

// Enumerate two successive extensions of an ordered six-clique without assuming
// nauty's classification. Repeated old point signatures are indistinguishable.
const fs=require("node:fs");

function checkRankEight(models) {
  const binomLoss = s => s*(s-1)/2-1;
  const pc = x => {let n=0;for(;x;x&=x-1)n++;return n;};
  const byIncidence=new Map();
  const stats={markedSixChoices:0,orderedModelWitnesses:0,completePairPartitions:0,viablePrivateCounts:0,
    seventhExtensions:0,eighthExtensions:0};
  const perModel=Array(models.length).fill(0);
  const permute=(xs,fn,pre=[])=>{if(!xs.length)return fn(pre);for(let i=0;i<xs.length;i++)
    permute(xs.slice(0,i).concat(xs.slice(i+1)),fn,[...pre,xs[i]]);};
  const key=columns=>String.fromCharCode(...columns.sort((a,b)=>a-b));
  for(let i=0;i<models.length;i++){
    const masks=models[i];
    for(let u=0;u<8;u++)for(let v=u+1;v<8;v++){
      const six=masks.filter((_,j)=>j!==u&&j!==v);
      if(six.some((m,j)=>six.slice(0,j).some(n=>(m&n)===0)))continue;
      stats.markedSixChoices++;
      permute(six,first=>{
        for(const extra of [[masks[u],masks[v]],[masks[v],masks[u]]]){
          const ord=first.concat(extra),col=Array.from({length:13},(_,j)=>ord.reduce((s,m,k)=>s|(((m>>j)&1)<<k),0));
          const k=key(col);const prior=byIncidence.get(k);
          if(prior!==undefined&&prior!==i)throw Error("isomorphic inputs");
          byIncidence.set(k,i);stats.orderedModelWitnesses++;
        }
      });
    }
  }
  const unseen=new Map(byIncidence);
  const pairs=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)pairs.push([i,j]);
  const allPairs=(1<<15)-1;
  const choices=Array.from({length:15},()=>[]);
  for(let m=1;m<64;m++){
    let use=0;for(let i=0;i<15;i++){const [a,b]=pairs[i];if((m>>a&1)&&(m>>b&1))use|=1<<i;}
    for(let i=0;i<15;i++)if(use>>i&1)choices[i].push({m,use});
  }
  function addLine(before,capacity,cost,bit,last){
    const types=[...new Set(before)];
    const selected=[];
    function subsets(start,used){
      const r=selected.length;
      let min=Math.max(0,3-r),max=Math.min(capacity,5-r);
      if(last){min=Math.max(min,capacity);max=Math.min(max,capacity);}
      for(let fresh=min;fresh<=max;fresh++){
        let loss=cost+binomLoss(r+fresh);
        if(loss+(last?0:2)>23)continue;
        const after=before.slice();for(const m of selected)after[after.indexOf(m)]|=bit;
        for(let z=0;z<fresh;z++)after.push(bit);
        if(last){
          stats.eighthExtensions++;
          const k=key(after),idx=unseen.get(k);
          if(idx===undefined)throw Error(byIncidence.has(k)?"duplicated marked geometry":"unclassified geometry");
          perModel[idx]++;unseen.delete(k);
        }else{stats.seventhExtensions++;addLine(after,capacity-fresh,loss,128,true);}
      }
      if(r===5)return;
      for(let j=start;j<types.length;j++)if(!(used&types[j])){
        selected.push(types[j]);subsets(j+1,used|types[j]);selected.pop();
      }
    }
    subsets(0,0);
  }
  function fill(core){
    const sizes=Array.from({length:6},(_,i)=>core.reduce((n,m)=>n+((m>>i)&1),0));
    const rows=core.slice();
    function privateSites(i,cost){
      if(i===6){stats.viablePrivateCounts++;addLine(rows,13-rows.length,cost,64,false);return;}
      for(let s=Math.max(3,sizes[i]);s<=5;s++){
        const c=cost+binomLoss(s),added=s-sizes[i];
        if(c+2*(5-i)+4>23||rows.length+added>13)continue;
        for(let k=0;k<added;k++)rows.push(1<<i);
        privateSites(i+1,c);rows.length-=added;
      }
    }
    privateSites(0,0);
  }
  function partitions(left,core){
    if(!left){stats.completePairPartitions++;fill(core);return;}
    if(core.length>=13)return;
    const pivot=31-Math.clz32(left&-left);
    for(const c of choices[pivot])if((left&c.use)===c.use)partitions(left^c.use,[...core,c.m]);
  }
  partitions(allPairs,[]);
  if(unseen.size||perModel.some(x=>x===0))throw Error("missing geometries");
  return {models:models.length,markedNormalForms:byIncidence.size,search:stats,formsByModel:perModel};
}

const masks=fs.readFileSync(__dirname+"/rank-eight-masks.csv","utf8").trim().split(/\r?\n/)
  .map(row=>row.split(",").map(Number));
console.log(JSON.stringify(checkRankEight(masks),null,2));
