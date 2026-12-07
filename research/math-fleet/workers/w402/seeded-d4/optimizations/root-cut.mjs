export function inspectDemands(g, depths) {
  const pop = x => {let n=0;while(x){x&=x-1;n++;}return n};
  const size=g.length, fresh=21-size, degree=g.map(pop), full=(1<<size)-1;
  const high=degree.reduce((s,d,i)=>s|(d>=4?1<<i:0),0);
  const cap=degree.map((d,i)=>i<2?Math.max(0,2-d):g[i]&(3|high)?Math.max(0,3-d):size);
  const eligible=degree.flatMap((d,i)=>d+fresh<(i<2?2:3)?[i]:[]);
  if(!eligible.length)return null;
  const possible=[],need=[], mark=cap.reduce((m,c,i)=>m|(c?1<<i:0),0);
  for(const u of eligible){
    let targets=full&mark&~(g[u]|1<<u);need.push((u<2?2:3)-degree[u]-fresh);
    function scan(v,used,left){
      let choices=g[v]&~used;
      if(left===1){targets&=~choices;return;}
      while(choices&&targets){const b=choices&-choices;choices^=b;scan(31-Math.clz32(b),used|b,left-1);}
    }
    for(const depth of depths)if(targets)scan(u,1<<u,depth);
    possible.push(targets);
  }
  const matches=Array.from({length:size},()=>[]);
  function assign(u,seenU,seenV){
    if(seenU[u])return false;
    seenU[u]=true;let todo=possible[u];while(todo){
      const b=todo&-todo;todo^=b;const v=31-Math.clz32(b);
      if(seenV[v]||matches[v].includes(u))continue;
      seenV[v]=true;
      if(cap[v]>matches[v].length){matches[v].push(u);return true;}
      for(let k=0;k<matches[v].length;k++){
        const prev=matches[v][k];if(assign(prev,seenU,seenV)){matches[v][k]=u;return true;}
      }
    }
    return false;
  }
  for(let u=0;u<eligible.length;u++)for(let j=0;j<need[u];j++){
    const seenU=[],seenV=[];if(!assign(u,seenU,seenV)){
      const who=eligible.filter((_,i)=>seenU[i]),dem=need.reduce((s,d,i)=>s+(seenU[i]?d:0),0);
      const counts=Array(size).fill(0);
      for(let i=0;i<eligible.length;i++)if(seenU[i])for(let v=0;v<size;v++)if(possible[i]&(1<<v))counts[v]++;
      const supply=counts.reduce((s,k,v)=>s+Math.min(k,cap[v]),0);
      if(supply>=dem)throw Error('augmenting path did not expose a deficient cut');
      return {who,demand:dem,supply};
    }
  }return null;
}
