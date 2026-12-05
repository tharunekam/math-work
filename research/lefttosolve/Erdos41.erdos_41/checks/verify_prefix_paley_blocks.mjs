// Verify ordinary integer B3 unions, prefix preservation, and exclusion of each old difference.
import assert from "node:assert/strict";
function experiment(prime,prefix,seed) {
  let state=seed>>>0;
  const rand=()=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return state/2**32;};
  const forbidden=new Set(prefix.flatMap(x=>prefix.filter(y=>y!==x).map(y=>x-y)));
  const roots=new Map();
  for(let x=1;x<prime;x++) if(!roots.has(x*x%prime))roots.set(x*x%prime,x);
  const cells=[...roots.keys()].sort((a,b)=>a-b).slice(0,3*Math.floor(roots.size/3));
  const index=new Map(cells.map((s,i)=>[s,i]));
  const neighbors=cells.map(s=>[...forbidden].map(t=>index.get(s+t)).filter(j=>j!==undefined));
  const degree=Math.max(...neighbors.map(a=>a.length)), q=1/(degree+2);
  const bits=cells.map(()=>rand()<q);
  const full=cells.map((s,i)=>bits[i]&&neighbors[i].every(j=>!bits[j])&&rand()<(1-q)**(degree-neighbors[i].length));
  const colors=[[],[],[]], pairs=[[0,1],[0,2],[1,2]], radix=16*prime+16;
  const encode=v=>v[0]+2*prime+radix*(v[1]+2*prime+radix*(v[2]+2*prime));
  cells.forEach((s,i)=>{
    const x=roots.get(s), u=[s*((prime+1)/2)%prime,x,x**3%prime];
    const endpoints=[encode(u),encode([s-u[0],-u[1],-u[2]])];
    const use=full[i]?[0,1]:[rand()<0.5?0:1];
    const colorPair=pairs[Math.floor(3*i/cells.length)];
    for(const k of use)colors[colorPair[k]].push({value:endpoints[k],cell:i});
  });
  const m=Math.min(...colors.map(a=>a.length));
  for(const c of colors)c.length=m;
  const vertices=colors.flat();
  const low=Math.min(...vertices.map(v=>v.value)), high=Math.max(...vertices.map(v=>v.value));
  const offset=3*(high-low+Math.max(...prefix)+1)+1-low;
  const outer=vertices.map(v=>v.value+offset);
  const A=prefix.concat(outer);
  const allSums=new Set();
  for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){
    const s=A[i]+A[j]+A[k];assert(!allSums.has(s));allSums.add(s);
  }
  const pairsums=new Set();
  for(let i=0;i<outer.length;i++)for(let j=i;j<outer.length;j++)pairsums.add(outer[i]+outer[j]);
  for(const s of pairsums)for(const t of forbidden)assert(!pairsums.has(s+t));
  const kept=cells.map((s,i)=>vertices.filter(v=>v.cell===i).length===2);
  let allowedRecords=0;
  for(let i=0;i<cells.length;i++)if(kept[i])for(let j=i+1;j<cells.length;j++)if(kept[j]){
    assert(!forbidden.has(cells[j]-cells[i]));
    if(Math.floor(3*i/cells.length)===Math.floor(3*j/cells.length))allowedRecords++;
  }
  assert(allowedRecords>0);
  return {prime,prefix,m,fullCells:kept.filter(Boolean).length,allowedRecords,distinctTriples:allSums.size};
}
console.log(JSON.stringify([experiment(211,[0,1,4],42),experiment(307,[0,1,4],91)]));
