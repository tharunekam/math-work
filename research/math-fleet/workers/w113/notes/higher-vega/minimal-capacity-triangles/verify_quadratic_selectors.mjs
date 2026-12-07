import {negativePartPSD} from './quadratic_minorant.mjs';
import {midpoint} from './capacity_geometry.mjs';

export function physicalCheck(adjacency,polytope) {
  const sites=polytope.sites, n=sites.length;
  const matrix=sites.map(i=>sites.map(j=>(adjacency[i]>>j)&1));
  const palette=new Map(), stats={roots:0,leaves:0,splits:0,policies:0,polarizations:0,depth:0};
  function check(value,message){if(!value)throw Error(message);}
  function bank(v) {
    const key=v.join(',');
    if(palette.has(key))return palette.get(key);
    const nz=v.map((x,k)=>x?k:-1).filter(x=>x>=0),mass=v.reduce((s,x)=>s+x,0),options=[];
    function include(y) {
      check(y.every((x,k)=>Number.isSafeInteger(x)&&x>=0&&x<=2*v[k])&&y.reduce((s,x)=>s+x,0)===mass,'physical half');
      const d=matrix.map(row=>row.reduce((s,x,k)=>s+x*y[k],0));
      const self=y.reduce((s,x,k)=>s+x*d[k],0);
      check(Number.isSafeInteger(50*self)&&Number.isSafeInteger(8*mass*mass),'corner product overflow');
      if(50*self<=8*mass*mass) options.push({y,d});
    }
    for(let mask=0;mask<2**nz.length;mask++) {
      const full=Array(n).fill(0);
      for(let i=0;i<nz.length;i++) if(mask>>i&1) full[nz[i]]=2*v[nz[i]];
      const rest=mass-full.reduce((s,x)=>s+x,0);
      if(rest<0)continue;
      if(!rest){include(full);continue;}
      for(const k of nz) if(!full[k]&&rest<2*v[k]) {
        const half=full.slice();half[k]=rest;include(half);
      }
    }
    const data={mass,options};palette.set(key,data);return data;
  }
  function inspect(corners,proof,depth=0) {
    if(!depth)stats.roots++;
    stats.depth=Math.max(stats.depth,depth);
    const psd=!!proof?.psd;
    if(psd)proof=proof.psd;
    if(!Array.isArray(proof)) {
      check(proof&&Array.isArray(proof.split)&&proof.split.length===2,'bisection');
      const [i,j]=proof.split;
      check(Number.isInteger(i)&&Number.isInteger(j)&&i>=0&&j>=0&&i<n&&j<n&&i!==j,'bisection indices');
      const v=midpoint(corners[i],corners[j]),left=corners.slice(),right=corners.slice();
      left[i]=v;right[j]=v;stats.splits++;
      inspect(left,proof.left,depth+1);inspect(right,proof.right,depth+1);return;
    }
    const all=corners.map(bank),Q=1000000;
    check(proof.length>0&&proof.every(t=>Array.isArray(t)&&t.length===n+1),'selector family');
    check(proof.every(t=>Number.isSafeInteger(t[0])&&t[0]>0)&&proof.reduce((s,t)=>s+t[0],0)===Q,'probabilities');
    const terms=proof.map(([p,...indices])=>({p,choices:indices.map((k,j)=>{
      check(Number.isInteger(k)&&0<=k&&k<all[j].options.length,'physical option');
      return all[j].options[k];
    })}));
    const G=Array.from({length:n},()=>Array(n).fill(0n));
    for(let i=0;i<n;i++)for(let j=0;j<=i;j++) {
      let numerator=0n;
      for(const {p,choices} of terms) {
        const x=choices[i].y, d=choices[j].d;
        let cost=0;for(let k=0;k<n;k++) cost+=x[k]*d[k];
        check(Number.isSafeInteger(cost),'cross product');
        numerator+=BigInt(p)*BigInt(cost);
      }
      G[i][j]=G[j][i]=4n*BigInt(Q)*BigInt(all[i].mass)*BigInt(all[j].mass)-25n*numerator;
      if(!psd)check(G[i][j]>=0n,'mixed energy');
      stats.polarizations++;
    }
    if(psd)check(negativePartPSD(G),'positivity of rational quadratic minorant');
    stats.leaves++;stats.policies+=terms.length;
  }
  return {inspect,stats};
}
