function solveTwoClauses(input, plan, options={}) {
  const n=218;
  const bit=Array.from({length:n},(_,i)=>1n<<BigInt(i));
  const index=new Map(bit.map((b,i)=>[b,i]));
  const indices=function*(mask){while(mask){const b=mask&-mask;yield index.get(b);mask^=b}};
  const size=mask=>{let count=0;while(mask){mask&=mask-1n;++count}return count};
  const rows=[];
  for(let d=1;14*d<n;d++)for(let a=0;a+14*d<n;a++){let row=0n;for(let i=0;i<15;i++)row|=bit[a+i*d];rows.push(row)}
  const triples=Array.from({length:n},(_,p)=>Array.from({length:n},(_,q)=>{
    if(p===q)return 0n;
    let ans=0n;for(const t of [2*p-q,2*q-p,(p+q)/2])if(Number.isInteger(t)&&0<=t&&t<n)ans|=bit[t];
    return ans;
  }));
  const mask=indices=>indices.reduce((a,p)=>a|bit[p],0n);
  const red0=mask(input.red), possible0=mask(input.possible);
  const graph0=new Array(n).fill(0n);
  const addRed=(g,r)=>g.map((row,i)=>row|triples[i][r]);
  for(const r of indices(red0))for(let i=0;i<n;i++)graph0[i]|=triples[i][r];
  const stats={branches:0,leaves:0,red:0,blue:0,learned:0,failedPositive:0,failedNegative:0,contradictoryNode:0,implications:0,deepestChain:0, binaryEdges:0,probePairs:0,probeBlue:0,probeRed:0,probeBoth:0,deepProbe:0};
  const cap=options.cap??100000;
  function visit(red,possible,live,graph,branch,round=0){
    if(stats.branches>cap)throw Error('branch ceiling');
    if(!live.length)throw Error('compatible coloring survived');
    const free=possible&~red, small=[], pairs=[];
    let best=16, chosen=-1, remove=0n, makeRed=-1, recommended=-1, bestScore=-1, lastScore=0;
    for(const row of live){
      const choices=row&possible, length=size(choices);
      if(!length){++stats.leaves;return}
      if(length<best){best=length;for(const v of indices(choices))chosen=v}
      if(length===2)pairs.push([...indices(choices)]);
      if(length>1&&length<=5&&small.length<24)small.push(choices);
      if(length>1){let common=free;for(const p of indices(choices))common&=graph[p];remove|=common}
    }
    if(best>1){
      const before=stats.learned;
      graph=graph.slice();
      for(const row of small)for(const p of indices(free)){
        const left=row&~graph[p];
        if(!left){remove|=bit[p];continue}
        let ex=free;
        for(const r of indices(left))ex&=graph[r]|triples[p][r];
        ex&=~(graph[p]|bit[p]);
        for(const q of indices(ex)){graph[p]|=bit[q];graph[q]|=bit[p];++stats.learned}
      }
      if(!remove&&pairs.length&&options.binary){
        const partners=Array.from({length:n},()=>[]);
        for(const [p,q] of pairs){partners[p].push(q);partners[q].push(p)}
        function impossible(point,positive){
          let trueMask=0n, falseMask=0n;
          const fifo=[[point,positive,0]];
          for(let j=0;j<fifo.length;j++){
            const [p,v,length]=fifo[j], b=bit[p];
            if((v?falseMask:trueMask)&b){stats.deepestChain=Math.max(stats.deepestChain,length);return true}
            if((v?trueMask:falseMask)&b)continue;
            ++stats.implications;
            if(v){trueMask|=b;for(const q of indices(graph[p]&free&~falseMask))fifo.push([q,false,length+1])}
            else{falseMask|=b;for(const q of partners[p])if(!(trueMask&bit[q]))fifo.push([q,true,length+1])}
          }
          if(positive&&options.implicationEdges){
            let extra=falseMask&~(graph[point]|bit[point]);
            for(const q of indices(extra)){graph[point]|=bit[q];graph[q]|=bit[point];++stats.binaryEdges;++stats.learned}
          }
          return false;
        }
        for(const p of indices(free)){
          const pos=impossible(p,true);
          const neg=partners[p].length&&impossible(p,false);
          if(pos&&neg){++stats.contradictoryNode;++stats.leaves;return}
          if(pos){remove|=bit[p];++stats.failedPositive}
          if(neg&&makeRed===-1){makeRed=p;++stats.failedNegative}
        }
      }
      if(!remove&&makeRed===-1&&options.probe){
        function contradiction(point,value){
          let r=red,avail=possible,g=graph,active=live,depth=0;
          function take(p){
            const b=bit[p];
            if(!(avail&b)||(g[p]&r))return false;
            r|=b;avail&=~g[p];g=addRed(g,p);
            active=active.filter(row=>!(row&b));
            return true;
          }
          if(value){if(!take(point))return true}else avail&=~bit[point];
          for(;;){
            let forced=-1;
            for(const row of active){
              const choices=row&avail;
              if(!choices){stats.deepProbe=Math.max(stats.deepProbe,depth);return true}
              if(forced===-1&&!(choices&(choices-1n)))forced=index.get(choices);
            }
            if(forced===-1){lastScore=size(possible & ~avail)+3*depth;return false}
            if(!take(forced))return true;
            ++depth;
          }
        }
        const priority=[];
        for(const choices of small)for(const p of indices(choices))if(!priority.includes(p))priority.push(p);
        for(const p of indices(free))if(!priority.includes(p))priority.push(p);
        for(const p of priority.slice(0,options.probe)){
          ++stats.probePairs;
          const pos=contradiction(p,true),sp=lastScore,neg=contradiction(p,false),sn=lastScore;
          if(!pos&&!neg&&options.score){const m=Math.min(sp,sn),M=Math.max(sp,sn);const score=options.score===1?(1+sp)*(1+sn):options.score===2?8*m+M:sp+sn;if(score>bestScore){bestScore=score;recommended=p}}
          if(pos&&neg){++stats.probeBoth;++stats.leaves;return}
          if(pos){++stats.probeBlue;remove|=bit[p]}
          if(neg&&makeRed===-1){++stats.probeRed;makeRed=p}
        }
      }
      if(remove){stats.blue+=size(remove);visit(red,possible&~remove,live,graph,branch);return}
      if(makeRed!==-1){best=1;chosen=makeRed}
      else if(stats.learned>before&&round<2){visit(red,possible,live,graph,branch,round+1);return}
      else if(recommended>=0)chosen=recommended;
      else if(branch<plan.length&&plan[branch]>=0&&(free&bit[plan[branch]]))chosen=plan[branch];
    }
    const b=bit[chosen], next=branch<plan.length?2*branch+1:plan.length;
    if(best===1)++stats.red;else ++stats.branches;
    let remaining=possible&~graph[chosen];
    for(const r of indices(red))remaining&=~triples[chosen][r];
    visit(red|b,remaining,live.filter(m=>!(m&b)),addRed(graph,chosen),best===1?branch:next);
    if(best>1)visit(red,possible&~b,live,graph,next+1);
  }
  visit(red0,possible0,rows.filter(row=>!(red0&row)),graph0,0);
  if(stats.branches+1!==stats.leaves)throw Error('binary cover incomplete');
  return stats;
}

import fs from 'node:fs';
import path from 'node:path';
const [inputDir,planDir,out]=process.argv.slice(2);
const rows=[];
for(const id of [1146,731,498,1152,1047,1051,122,1343]){
  const input=JSON.parse(fs.readFileSync(path.join(inputDir,'state-'+id+'.json')));
  const planPath=path.join(planDir,'plan-'+id+'.json');
  const plan=fs.existsSync(planPath)?JSON.parse(fs.readFileSync(planPath)).plan_by_split_index:input.planner.plan_by_split_index;
  const probed=solveTwoClauses(input,plan,{binary:true,implicationEdges:true,probe:20});
  rows.push({id,probed});
  fs.writeFileSync(out,JSON.stringify({rows},null,2)+'\n');
  console.log(id,probed.leaves,probed.probePairs,probed.deepProbe);
}
