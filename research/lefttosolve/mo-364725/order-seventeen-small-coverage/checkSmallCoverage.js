"use strict";
function census(){
  const labels=Array(8).fill(0), stats={partitions:0,edgeSets:0,valid:{},residual:0,clean:0};
  const assert=(p,m)=>{if(!p)throw Error(m)};
  function visit(){
    stats.partitions++;
    const groups=Array.from({length:Math.max(...labels)+1},()=>[]);
    labels.forEach((l,i)=>groups[l].push(i));
    const pairs=[];
    for(const g of groups)for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++)pairs.push([g[i],g[j]]);
    for(let mask=0;mask<(1<<pairs.length);mask++){
      stats.edgeSets++;
      const degree=Array(8).fill(0),edges=Array(groups.length).fill(0);let q=0;
      for(let j=0;j<pairs.length;j++)if(mask&(1<<j)){const [v,w]=pairs[j];degree[v]++;degree[w]++;edges[labels[v]]++;q++}
      if(q<6||q>9)continue;
      const d=Array(8).fill(0);
      function check(u){
        const c=q+u,e=2*q+u;
        if(c!==8&&c!==9)return;
        if(degree.some((v,i)=>v+d[i]<2))return;
        const key=c+"/"+e;stats.valid[key]=(stats.valid[key]||0)+1;
        const clean=groups.some(g=>g.length===4&&g.every(i=>d[i]===0));
        if(clean){stats.clean++;return}
        stats.residual++;
        assert(c===9&&e===16,"coverage");
        assert(groups.map(g=>g.length).sort((a,b)=>a-b).join(",")==="2,3,3","partition");
        for(let l=0;l<groups.length;l++){
          const g=groups[l];assert(edges[l]===g.length*(g.length-1)/2,"complete internal group");
          assert(g.every(i=>d[i]===(g.length===2?1:0)),"dangling profile");
        }
        const tri=groups.filter(g=>g.length===3).map(g=>new Set(g.map(i=>i>>1)));
        const miss=tri.map(g=>[0,1,2,3].find(i=>!g.has(i)));
        assert(miss[0]!==miss[1],"distinct missing indices");
        const two=groups.find(g=>g.length===2).map(i=>i>>1).sort((a,b)=>a-b);
        assert(two.join(",")===miss.sort((a,b)=>a-b).join(","),"pair indices");
      }
      check(0);
      for(let i=0;i<8;i++){d[i]++;check(1);for(let j=i;j<8;j++){d[j]++;check(2);d[j]--}d[i]--}
    }
  }
  function rec(i,max){if(i===8){visit();return}for(let l=0;l<=max+1;l++){if(i%2&&labels[i-1]===l)continue;labels[i]=l;rec(i+1,Math.max(max,l))}}
  rec(0,-1);return stats;
}
console.log(JSON.stringify(census(),null,2));
