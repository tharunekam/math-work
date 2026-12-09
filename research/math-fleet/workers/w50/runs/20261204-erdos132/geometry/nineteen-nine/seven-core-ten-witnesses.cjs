'use strict';
function tenWitness(cell,cap=7,highDegree=false){
 const {labels,pins,nonpins,dist}=cell,n=7;if(pins.length!==n||cap!==7)throw Error('seven anchors and seven labels required');
 const sites=[...pins,...nonpins.map(v=>v.x)],id=new Map(),ds=sites.map((a,i)=>sites.map((b,j)=>{if(i===j)return -1;const d=dist(a,b);if(!id.has(d))id.set(d,id.size);return id.get(d);}));
 const old=new Set(labels.map(v=>id.get(v))),sel=Array.from({length:n},(_,i)=>i),words=new Set();let triples=0,passed=0;
 function inspect(tags){triples++;if(tags.size!==cap)return;
  const idx=new Map([...tags].map((v,j)=>[v,j])),counts=Array(cap).fill(0),deg=Array.from({length:10},()=>Array(cap).fill(0)),word=[];
  let edges=Array.from({length:10},()=>[]);for(let i=0;i<10;i++)for(let j=i+1;j<10;j++){const d=idx.get(ds[sel[i]][sel[j]]);edges[i][j]=d;word.push(d);counts[d]++;deg[i][d]++;deg[j][d]++;}
  for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let c=0;c<cap;c++)if(counts[c]-deg[i][c]-deg[j][c]+(edges[i][j]===c?1:0)===0)return;
  if(deg.some(r=>r.some(v=>v>=7))!==highDegree)return;passed++;words.add(word.join(''));
 }
 function scan(start,tags){if(sel.length===10){inspect(tags);return;}
  for(let j=start;j<sites.length;j++){const next=new Set(tags);for(const h of sel)next.add(ds[j][h]);if(next.size>cap)continue;sel.push(j);scan(j+1,next);sel.pop();}
 }scan(n,old);return {triples,passed,words:[...words]};
}
module.exports={tenWitness};
