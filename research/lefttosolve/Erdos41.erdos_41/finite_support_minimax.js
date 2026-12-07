'use strict';
function finiteSupportMinimax(support,target,upper) {
  let bound=upper.slice(),winner=null,nodes=0,attempts=0;
  const caps=()=>Array.from({length:target},(_,j)=>Math.floor((bound[0]*(j+1)**3-1)/bound[1]));
  let deadlines=caps();
  const list=[...new Set(support)].sort((a,b)=>a-b).filter(a=>a>=0&&a<=deadlines[target-1]);
  const used=new Uint8Array(3*deadlines[target-1]+1),row=[],pairs=[];
  function visit(future) {
    nodes++;
    const k=row.length,need=target-k;
    if(future.length<need)return;
    for(let a=0;a<need;a++)if(future[a]>deadlines[k+a])return;
    for(let j=0;j+need<=future.length&&future[j]<=deadlines[k];j++) {
      const x=future[j],fresh=[];
      attempts++;
      let ok=true;
      const mark=t=>{if(used[t])ok=false;else {used[t]=1;fresh.push(t)}};
      for(const pair of pairs){mark(x+pair);if(!ok)break}
      if(ok)for(const a of row){mark(2*x+a);if(!ok)break}
      if(ok)mark(3*x);
      if(ok) {
        const plen=pairs.length;
        for(const a of row)pairs.push(a+x);pairs.push(2*x);row.push(x);
        if(need===1){
          let p=0,q=1;
          for(let i=0;i<target;i++)if(row[i]*q>p*(i+1)**3){p=row[i];q=(i+1)**3}
          if(p*bound[1]<bound[0]*q){bound=[p,q];winner=row.slice();deadlines=caps()}
        }else{
          const rest=[];
          for(let l=j+1;l<future.length;l++) {
            const y=future[l];
            if(y>deadlines[target-1])break;
            if(used[3*y])continue;
            if(row.some(a=>used[2*y+a]))continue;
            if(pairs.some(p=>used[y+p]))continue;
            rest.push(y);
          }
          visit(rest);
        }
        row.pop();pairs.length=plen;
      }
      for(const t of fresh)used[t]=0;
    }
  }
  visit(list);
  return {bound,winner,nodes,attempts};
}

if (typeof module !== 'undefined') module.exports = {finiteSupportMinimax};
if (typeof module !== 'undefined' && require.main === module) {
  const fs=require('node:fs');
  const [input,target,p,q,...indices]=process.argv.slice(2);
  const data=JSON.parse(fs.readFileSync(input,'utf8')).source_rows;
  const support=indices.flatMap(i=>data[Number(i)][1]);
  console.log(JSON.stringify(finiteSupportMinimax(support,Number(target),[Number(p),Number(q)])));
}
