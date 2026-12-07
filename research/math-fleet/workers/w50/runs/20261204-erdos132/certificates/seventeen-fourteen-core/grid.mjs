import {readFileSync} from 'node:fs';
const data=JSON.parse(readFileSync(new URL('../finite-sixteen-catalogue/lattice-shapes.json',import.meta.url),'utf8'));
function gridCheck(base) {
  const Q=(u,v)=>u*u+u*v+v*v;
  const dist=(p,q)=>Q(p[0]-q[0],p[1]-q[1]);
  const palette=new Set([1,3,4,7,9,12,13]), grid=[];
  for(let a=-7;a<=7;a++)for(let b=-7;b<=7;b++)grid.push([a,b]);
  let markedCores=0,acceptedObservers=0;
  const bySize={};
  const choose=(a,mask)=>a.filter((_,i)=>(mask>>i)&1);
  for(let cm=0;cm<1<<base.length;cm++){
    const core=choose(base,cm);
    if(core.length!==14)continue;
    const pre=new Set();
    for(let j=0;j<14;j++)for(let i=0;i<j;i++)pre.add(dist(core[i],core[j]));
    if(pre.size!==7||[...pre].some(q=>!palette.has(q)))continue;
    markedCores++;
    const extra=grid.filter(p=>!core.some(q=>dist(p,q)===0)&&
      new Set(core.map(q=>dist(p,q)).filter(d=>!palette.has(d))).size<=1);
    acceptedObservers+=extra.length;
    for(let om=0;om<1<<extra.length;om++){
      const a=choose(extra,om), hist=new Map(), sites=core.concat(a);
      for(let j=0;j<sites.length;j++)for(let i=0;i<j;i++){
        const q=dist(sites[j],sites[i]);hist.set(q,(hist.get(q)||0)+1);
      }
      if(hist.size>8)continue;
      const n=sites.length,f=[...hist.values()],entry=bySize[n]??{count:0,minRare:n,minPeak:n*n};
      entry.count++;entry.minRare=Math.min(entry.minRare,f.filter(q=>q<=n).length);
      entry.minPeak=Math.min(entry.minPeak,Math.max(...f));bySize[n]=entry;
    }
  }
  return {markedCores,acceptedObservers,bySize};
}
const out={};
for(const name of ['E1','E2','F'])out[name]=gridCheck(data[name]);
console.log(JSON.stringify(out,null,2));
