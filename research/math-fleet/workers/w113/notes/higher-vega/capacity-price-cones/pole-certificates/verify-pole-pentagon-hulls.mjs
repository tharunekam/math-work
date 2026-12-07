import {physicalAdj} from './verify-pole-physical-skeleton.mjs';
import {popcount} from './verify-balanced-pentagon-pairs.mjs';

function rankOverRationals(rows) {
  const matrix=rows.map(r=>r.map(BigInt)), n=matrix[0].length;
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const c=a%b;a=b;b=c;}return a;};
  let rank=0;
  for(let j=0;j<n && rank<matrix.length;j++) {
    const pivot=matrix.findIndex((r,i)=>i>=rank&&r[j]!==0n);
    if(pivot<0)continue;
    [matrix[rank],matrix[pivot]]=[matrix[pivot],matrix[rank]];
    for(let i=rank+1;i<matrix.length;i++) {
      const c=matrix[i][j];
      if(!c)continue;
      const a=matrix[rank][j];
      for(let h=j;h<n;h++)matrix[i][h]=a*matrix[i][h]-c*matrix[rank][h];
      const divisor=matrix[i].reduce(gcd,0n);
      if(divisor>1n)for(let h=j;h<n;h++)matrix[i][h]/=divisor;
    }
    rank++;
  }
  return rank;
}

function polePentagons(adjacency,cycles) {
  const groups=[[0,1,2],[3,4,5],[6,7]],source={};
  for(const pole of [14,15]) {
    const neighborhood=adjacency[pole];
    const colors=groups.map(group=>{
      if(group.some(v=>group.some(u=>(adjacency[v]>>u)&1)))throw Error('core class is not independent');
      const unique=adjacency[group[0]]&neighborhood;
      if(popcount(unique)!==1 || group.some(v=>(adjacency[v]&neighborhood)!==unique)) {
        throw Error('nonconstant price within a core class');
      }
      return 31-Math.clz32(unique);
    });
    if(new Set(colors).size!==3 || popcount(neighborhood)!==4 ||
       adjacency.some((row,v)=>((neighborhood>>v)&1)&&(row&neighborhood)))throw Error('pole independence');
    const claim=cycles.filter(c=>popcount(c.mask&neighborhood)===2);
    const profile={};for(const c of claim){const count=popcount(c.mask&255);profile[count]=(profile[count]??0)+1;}
    const rank=rankOverRationals(claim.map(c=>adjacency.map((_,i)=>(c.mask>>i)&1)));
    source[pole]={independent_neighborhood:neighborhood,core_neighbor_by_group:colors,
      cycle_count:claim.length,core_site_histogram:profile,affine_dimension:rank-1,
      cycle_masks:claim.map(c=>c.mask)};
  }
  return source;
}

const adjacency=physicalAdj(), cycles=[];
for (let mask=1;mask<(1<<16);mask++) {
  if (popcount(mask)===5 && adjacency.every((neighbors,v)=>!((mask>>v)&1)||popcount(neighbors&mask)===2)) cycles.push({mask});
}
const result=polePentagons(adjacency,cycles);
for (const v of Object.values(result)) if (v.cycle_count!==80 || v.core_site_histogram[1]!==56 || v.core_site_histogram[2]!==24 || v.affine_dimension!==14) throw Error('physical pole census');
console.log(JSON.stringify(result,null,2));
