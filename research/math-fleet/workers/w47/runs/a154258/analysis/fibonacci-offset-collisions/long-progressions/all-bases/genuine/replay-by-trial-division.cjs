function independent(rows) {
  function prime(n){if(n<2)return false;if(n%2===0)return n===2;for(let f=3;f*f<=n;f+=2)if(n%f===0)return false;return true;}
  function f(n){if(n===0)return 0;let a=0,b=1;for(let i=1;i<n;i++){const c=a+b;a=b;b=c}return b}
  const universe=new Set(),coverage={},minima=[],hist={};let genuineEdges=0,matchEdges=0,capHits=0,negative=0,positive=0;
  for(let k=0;k<1024;k++){
    const packet=rows[k],n=1018081+k*10291,loc=new Map(),edges=[];if(packet.j!==k)throw Error("index");
    for(let t=2;f(t)**2<n;t++)for(let s=2;f(s)+f(t)**2<=n;s++){
      if(f(t)%2===0&&f(s)%2===0)continue;
      const p=n-f(s)-f(t)**2;
      if(p<3||p%2===0||!prime(p)){negative++;continue;}
      loc.set(p,true);edges.push([p,s,t]);positive++;
      if(k===124){if(![5,14,23].includes(s)&&![5,10,8].includes(t))throw Error("cover");capHits++}
    }
    if(packet.full.length!==loc.size||new Set(packet.full.map(e=>e[0])).size!==loc.size)throw Error("full");
    for(const [p,s,t] of packet.full){if(!loc.has(p)||!edges.some(e=>e[0]===p&&e[1]===s&&e[2]===t)||universe.has(p))throw Error("coverage");universe.add(p)}
    if(packet.six.length!==6||[0,1,2].some(i=>new Set(packet.six.map(e=>e[i])).size!==6))throw Error("not matching");
    for(const edge of packet.six)if(!edges.some(e=>e.every((v,i)=>v===edge[i])))throw Error("not genuine");
    genuineEdges+=edges.length;matchEdges+=packet.six.length;hist[loc.size]=(hist[loc.size]||0)+1;
    if(loc.size===11)minima.push({k,n});
  }
  if(universe.size!==29646||matchEdges!==6144||capHits!==14||Object.keys(hist).map(Number).some(n=>n<11))throw Error("totals");
  return {targets:1024,distinct_full_primes:universe.size,total_original_representations:genuineEdges,checked_matching_witnesses:matchEdges,
    eligible_composite_or_wrong_parity_boundary:negative,prime_representation_rows:positive,sharp_minimum_full_size:minima,sharp_six_cover_hits:capHits,complete_size_histogram:hist,exit:0};
}
if(require.main===module){const fs=require("node:fs"),path=require("node:path"),data=[];for(let b=0;b<64;b++){const source=fs.readFileSync(path.join(__dirname,"TruePack"+String(b).padStart(2,"0")+".lean"),"utf8");for(const line of source.split("\n")){const m=/^  \| (\d+) => \(\[(.*)\],\[(.*)\]\)$/.exec(line);if(!m)continue;const parse=t=>[...t.matchAll(/\((\d+),(\d+),(\d+)\)/g)].map(z=>z.slice(1).map(Number));data.push({j:b*16+Number(m[1]),full:parse(m[2]),six:parse(m[3])})}}console.log(JSON.stringify(independent(data),null,2));}
