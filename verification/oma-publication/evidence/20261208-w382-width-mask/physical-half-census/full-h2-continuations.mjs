import { capacityOracles, hittingBudget, progressionConstraints } from "./continuation.mjs";

function censusHalves(rank, options={}) {
  const bySuffixRank={},summaries=[];
  let total=0;
  const pop=new Uint8Array(1<<23);
  const free=new Uint8Array(1<<23);
  free[0]=1;
  for(let word=1;word<free.length;word++){
    pop[word]=1+pop[word&(word-1)];
    if(!free[word&(word-1)])continue;
    let d=1;
    for(;d<=7;d++)if(word&(word>>>d)&(word>>>(2*d))&(word>>>(3*d)))break;
    if(d===8)free[word]=1;
  }
  const factors=Array.from({length:23},(_,i)=>4**i);
  function spread(w){let v=0;while(w){const bit=w&-w;v+=factors[31-Math.clz32(bit)];w^=bit}return v}
  for(const p of [0,1]) {
    const n=23-p,m=22+p,q=1-p;
    const cross=[];
    for(let d=1;3*d<45;d+=2)for(let a=0;a+3*d<45;a++){
      let fixed=[],moving=[];
      for(let j=a;j<=a+3*d;j+=d) {
        if((j%2)===p)fixed.push(1<<((j-p)/2));
        else moving.push(1<<((j-q)/2));
      }
      cross.push([fixed[0]|fixed[1],moving[0],moving[1]]);
    }
    const local={parity:p,crossProgressions:cross.length,seeds:{},byFixedRank:{},minimumBoard:Infinity,maximumBoard:0,searchNodes:0,solutions:0,maximumDepth:0};
    const adj=new Int32Array(m);
    const all=(1<<m)-1;
    let wholeSeed,expected,seedCount=0;
    function search(allowed,chosen,need,depth) {
      local.searchNodes++;
      if(need===0){
        const word=wholeSeed+spread(chosen)*(1<<q);
        local.minimumBoard=Math.min(local.minimumBoard,word); local.maximumBoard=Math.max(local.maximumBoard,word);
        local.byFixedRank[rank-expected]=(local.byFixedRank[rank-expected]||0)+1;
        local.solutions++;total++;const bucket=pop[Math.floor(word/4194304)];(bySuffixRank[bucket]??=[]).push(word);
        local.maximumDepth=Math.max(local.maximumDepth,depth);return;
      }
      if(pop[allowed]<need)return;
      let options=allowed,bestBit=0,bestCount=-1;
      while(options){const bit=options&-options;options^=bit;const v=31-Math.clz32(bit);
        const score=pop[allowed&adj[v]];
        if(score>bestCount){bestCount=score;bestBit=bit}
      }
      const rest=allowed^bestBit,v=31-Math.clz32(bestBit);
      if(pop[rest]>=need)search(rest,chosen,need,depth+1);
      if(free[chosen|bestBit])search(rest&~adj[v],chosen|bestBit,need-1,depth+1);
    }
    for(let seed=0;seed<1<<n;seed++){
      const minimum=p===0?Math.ceil(rank/2):Math.floor(rank/2)+1;
      if(!free[seed]||pop[seed]<minimum)continue;
      expected=rank-pop[seed];
      if(expected>m)continue;
      if(options.seedsPerParity&&seedCount>=options.seedsPerParity)break;
      seedCount++;
      local.seeds[pop[seed]]=(local.seeds[pop[seed]]||0)+1;
      wholeSeed=spread(seed)*(1<<p);
      adj.fill(0);
      for(const [fixed,u,v] of cross)if((seed&fixed)===fixed){
        adj[31-Math.clz32(u)]|=v;
        adj[31-Math.clz32(v)]|=u;
      }
      search(all,0,expected,0);
    }
    summaries.push(local);
  }
  
  return {rank,summaries,uniquePhysicalCompletions:total,bySuffixRank};
}

function completeOppositeByRank(words,rank,induce,capacity,solve){
  words.sort((a,b)=>a-b);
  const reports=[];
  for(let i=0;i<words.length;i+=1024){
    const part=words.slice(i,i+1024);
    let nodes=0,packing=0,bounds=0,max=0,hardest=null;
    for(const word of part){
      const result=solve(word,41-rank,induce,capacity);
      if(!result.pass)throw Error("41-point completion for fixed half "+word);
      nodes+=result.nodes;packing+=result.lowerBoundCuts;bounds+=result.capacityCuts;
      if(result.nodes>max){max=result.nodes;hardest=word}
    }
    reports.push({start:i,first:part[0],last:part.at(-1),count:part.length,nodes,packing,bounds,max,hardest});
  }
  return reports;
}

const all = censusHalves(22);
const induce = progressionConstraints();
const { upper } = capacityOracles();
const reports = {};
for (const [rank, words] of Object.entries(all.bySuffixRank)) {
  reports[rank] = completeOppositeByRank(words, 22, induce, upper, hittingBudget);
}
console.log(JSON.stringify(reports, null, 2));
