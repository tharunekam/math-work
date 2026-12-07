'use strict';

function cover(stock,checker,assign,fit,planes,packets,root,rounds=16) {
  const n=30,threshold=stock.energy.find(row=>row.n===n).finalThreshold;
  const ids=Object.keys(packets),leaves=[];
  const ranking=Object.fromEntries(ids.map(id=>[id,Array.from({length:29},(_,i)=>i+1).sort((a,b)=>{
    const wa=BigInt(packets[id].ref.weights[a]),wb=BigInt(packets[id].ref.weights[b]);return wa>wb?-1:wa<wb?1:a-b;
  })]));
  const minimum=p=>p.concat(Array.from({length:29},(_,i)=>i+1).filter(k=>!p.includes(k))).reduce((v,d,j)=>v+(d-j-1)**2,0);
  let high=0,mass=0n,edges=0,smallest=null;
  const factorial=k=>{let v=1n;for(let j=2;j<=k;j++)v*=BigInt(j);return v;};
  function walk(p) {
    if(minimum(p)>=threshold) {high++;mass+=factorial(29-p.length);return;}
    for(const id of ids) {
      const z=planes[id], word=p.concat(ranking[id].filter(d=>!p.includes(d)));
      const lower=word.reduce((v,d,j)=>v+z.cost[d][j+1],z.base);
      if(lower>0) {leaves.push({prefix:p,reference:id,lower});mass+=factorial(29-p.length);smallest=smallest===null?lower:Math.min(lower,smallest);return;}
    }
    const r=fit(stock,checker,assign,n,p,rounds);
    if(r.receipt) {leaves.push(r.witness);mass+=factorial(29-p.length);edges+=r.receipt.dual_inequalities;const lower=Number(r.receipt.lower_hundred_millionths);smallest=smallest===null?lower:Math.min(lower,smallest);return;}
    if(p.length===29)throw Error('uncovered endpoint '+p.join(','));
    for(let d=1;d<n;d++)if(!p.includes(d))walk([...p,d]);
  }
  walk(root);
  if(mass!==factorial(29-root.length))throw Error('mass');
  return {root,threshold,high,edges,smallest,mass:String(mass),leaves};
}
module.exports={cover};
