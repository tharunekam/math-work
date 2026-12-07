import {physicalPentagon} from './quadratic_minorant.mjs';
import {midpoint} from './capacity_geometry.mjs';
import {mixedSearch} from './search_quadratic_selectors.mjs';

export function certificateSearch(adjacency,sites,{maxNodes=35,maxDepth=6,options=24,iterations=100}={}) {
  const solve=mixedSearch(adjacency,sites);
  return function certify(initial) {
    let nodes=0;
    function visit(corners,depth) {
      if(nodes>=maxNodes) return null;
      nodes++;
      const {witness,bad}=solve(corners,options,iterations);
      if(witness) return witness;
      if(depth>=maxDepth || !bad.length) return null;
      const scores=Array(corners.length).fill(0);
      for(const [i,j,value] of bad){const w=(value-.02)*100000+1;scores[i]+=w;scores[j]+=w;}
      let best=-Infinity,chosen=null;
      const exact=corners.map(v=>physicalPentagon(adjacency,sites,v)),inter=[];
      for(let i=0;i<corners.length;i++)for(let j=0;j<i;j++)if(exact[i]&&exact[j]&&!physicalPentagon(adjacency,sites,midpoint(corners[i],corners[j])))inter.push([i,j]);
      const conflicts=bad.filter(([i,j])=>inter.some(([a,b])=>i===a&&j===b));
      const eligible=conflicts.length?conflicts:inter.length?inter:bad;
      for(const [i,j] of eligible) {
        const a=corners[i],b=corners[j],A=a.reduce((s,x)=>s+x,0),B=b.reduce((s,x)=>s+x,0);
        let dist=0;for(let k=0;k<a.length;k++)dist+=Math.abs(a[k]/A-b[k]/B);
        const score=dist*(1+scores[i]+scores[j]);
        if(score>best){best=score;chosen=[i,j];}
      }
      const [i,j]=chosen, mid=midpoint(corners[i],corners[j]);
      const left=corners.slice(),right=corners.slice();left[i]=mid;right[j]=mid;
      const L=visit(left,depth+1);
      if(!L)return null;
      const R=visit(right,depth+1);
      return R?{split:[i,j],left:L,right:R}:null;
    }
    return visit(initial,0);
  };
}
