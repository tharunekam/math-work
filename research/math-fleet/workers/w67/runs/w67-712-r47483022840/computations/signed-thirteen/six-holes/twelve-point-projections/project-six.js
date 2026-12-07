function restrictedFourHoleTypes() {
  const families={
    star:[[0,1],[0,2],[0,3],[4,5],[6,7],[8,9]],
    path:[[0,2],[0,1],[1,3],[4,5],[6,7],[8,9]],
    twoPaths:[[0,2],[0,3],[1,4],[1,5],[6,7],[8,9]],
    doubled:[[0,1],[0,1],[2,3],[4,5],[6,7],[8,9]]
  };
  const permutations=[];
  for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++){
    if(new Set([a,b,c,d]).size===4)permutations.push([a,b,c,d]);
  }
  function canon(holes) {
    let best;
    for(const p of permutations) {
      const sig=Array(12).fill(0);
      for(let j=0;j<4;j++)for(const v of holes[j])sig[v]|=1<<p[j];
      const key=sig.sort((a,b)=>a-b).map(x=>x.toString(16)).join("");
      if(best===undefined||key<best)best=key;
    }
    return best;
  }
  const output={};
  for(const [name,edges] of Object.entries(families)){
    const codes={},colors=[],counts=[0,0,0];
    function visit(j){
      if(j===6){
        for(let omit=0;omit<3;omit++){
          const use=[0,1,2].filter(k=>k!==omit);
          const holes=edges.flatMap(([x,y],i)=>colors[i]===omit?[]:[[x,y,10+use.indexOf(colors[i])]]);
          const key=canon(holes);
          codes[key]=(codes[key]||0)+1;
        }
        return;
      }
      for(let k=0;k<3;k++) {
        if(counts[k]===2 || colors.some((color,i)=>color===k&&edges[j].some(v=>edges[i].includes(v))))continue;
        counts[k]++;colors.push(k);visit(j+1);colors.pop();counts[k]--;
      }
    }
    visit(0);output[name]=codes;
  }
  return output;
}
module.exports={restrictedFourHoleTypes};