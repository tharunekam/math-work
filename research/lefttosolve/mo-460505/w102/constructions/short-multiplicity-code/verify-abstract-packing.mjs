import { readFileSync } from 'node:fs';

// Independent sorted-weight search using only the abstract four-block packing.
function chooseTwo(n) { return n*(n-1)/2; }
function balanced(groups, incidences) {
  if (incidences<0 || incidences>4*groups) return Infinity;
  if (groups===0) return 0;
  const q=Math.floor(incidences/groups);
  return groups*chooseTwo(q)+(incidences%groups)*q;
}
function starAllows(t,weight,pivotWeight,inside) {
  const occupied=1+3*pivotWeight, other=109-occupied, total=t+3*weight;
  const low=Math.max(inside*occupied,total-4*other);
  const high=Math.min((3+inside)*occupied,inside*occupied+t-inside,total);
  for(let x=low;x<=high;++x) {
    if(balanced(occupied,x)+balanced(other,total-x)<=chooseTwo(t)) return true;
  }
  return false;
}
function allStars(weights) {
  const prefix=[0];
  for(const w of weights) prefix.push(prefix.at(-1)+w);
  for(let pivot=0;pivot<112;++pivot) {
    if(pivot>0 && weights[pivot]===weights[pivot-1]) continue;
    const w=weights[pivot];
    for(let t=1;t<112;++t) {
      const withPivot=t>pivot?prefix[t]:prefix[t-1]+w;
      const withoutPivot=t>pivot?prefix[t+1]-w:prefix[t];
      if(!starAllows(t,withPivot,w,1) || !starAllows(t,withoutPivot,w,0)) return false;
    }
  }
  return true;
}
function neighborBounds(weights) {
  const zeros=weights.filter(w=>w===0).length;
  let degreeSum=0, zeroNeighbors=0;
  for(let t=1;t<=112;++t) {
    const pivot=weights[t-1];
    degreeSum+=1+3*pivot;
    zeroNeighbors+=Math.max(0,zeros-108+9*pivot);
    if(balanced(zeros,zeroNeighbors)>2*chooseTwo(t)) return false;
    let singleNeighbors=0;
    for(let j=t;j<112;++j) singleNeighbors+=Math.min(t,1+3*weights[j]);
    if(3*degreeSum>singleNeighbors+4*chooseTwo(t)) return false;
  }
  return true;
}
let visitedStates=0,highMomentCompletions=0;
function pureThresholds(lowerQ) {
  const list=[];
  for(let m=30;m<=108;++m) {
    const zeros=112-m, weights=[];
    function visit(limit,count,weight,square,neighbors) {
      ++visitedStates;
      const left=m-count, total=108-weight;
      if(!left) {
        if(total===0 && square>=lowerQ) {
          ++highMomentCompletions;
          const full=[...weights,...Array(zeros).fill(0)];
          if(neighborBounds(full) && allStars(full))
            list.push([square,Array.from({length:12},(_,i)=>weights.filter(w=>w>i).length)]);
        }
        return;
      }
      const extra=total-left;
      if(extra<0 || extra>left*(limit-1)) return;
      const filled=limit===1?0:Math.floor(extra/(limit-1));
      const residue=extra-filled*(limit-1);
      const remainingSquare=filled*limit**2+(residue?(1+residue)**2:0)+left-filled-(residue?1:0);
      if(square+remainingSquare<lowerQ) return;
      for(let w=Math.min(limit,extra+1);w>=Math.ceil(total/left);--w) {
        const t=count+1, sum=weight+w, adjacent=neighbors+Math.max(0,zeros-108+9*w);
        if(balanced(109,t+3*sum)>chooseTwo(t) || balanced(zeros,adjacent)>2*chooseTwo(t)) continue;
        weights.push(w);
        visit(w,t,sum,square+w*w,adjacent);
        weights.pop();
      }
    }
    visit(12,0,0,0,0);
  }
  return list;
}
const generated=pureThresholds(432).map(row=>JSON.stringify(row)).sort();
const receipt=JSON.parse(readFileSync(new URL('./block-packing-receipt.json',import.meta.url),'utf8'));
const frozen=Object.entries(receipt.profiles_after_star_and_neighbor_tests).flatMap(([q,ns])=>ns.map(n=>JSON.stringify([Number(q),n]))).sort();
if(JSON.stringify(generated)!==JSON.stringify(frozen)) throw Error('packing-only profiles differ');
console.log(JSON.stringify({minimum_queried:432,visited_states:visitedStates,full_prefix_candidates:highMomentCompletions,profiles_at_least_432:generated.map(JSON.parse),uses_cap_or_plane_geometry:false},null,2));
