// Run with Node.js 20 or newer. The computation uses only exact small integers.
const flatWeight = [0,12,24,36,39,51,75,108];
const capSize = [0,1,2,4,10,30,100,112];
const threshold = Array(13).fill(0);
const answers = {};
function leastRank(size, weight) {
  for (let r=0; r<=Math.min(7,size); ++r)
    if (size<=capSize[r] && weight<=flatWeight[r]) return r;
  return 8;
}
function rankWithExtension(size, weight, layer, support) {
  for (let r=leastRank(size,weight); r<=Math.min(7,size); ++r) {
    if (r<7 && (support-size<7-r || (layer-1)*(support-size-6+r)<33 || weight+6-r>75)) continue;
    return r;
  }
  return 8;
}
function admissible(support) {
  let weightAbove=0, rankSum=0, residueSize=0, residueWeight=0, negativeCount=0;
  for (let j=12;j>=1;--j) {
    const size=threshold[j], weight=j*size+weightAbove;
    const rank=rankWithExtension(size,weight,j,support);
    if(rank>7) return false;
    rankSum+=rank;
    const multiplicity=size-(threshold[j+1]||0);
    if(j%3) {residueSize+=multiplicity;residueWeight+=j*multiplicity}
    if(j%3===2) negativeCount+=multiplicity;
    weightAbove+=size;
  }
  if(rankSum>41) return false;
  let size=0, total=0;
  for(let w=12;w>=1;--w) {
    const count=threshold[w]-(threshold[w+1]||0);
    for(let i=0;i<count;++i) {
      ++size;
      total+=w;
      if(balanced(109,size+3*total)>chooseTwo(size)) return false;
    }
  }
  const r=leastRank(residueSize,residueWeight);
  if(2*r>residueSize || (2*r===residueSize && (negativeCount-r)%2!==0)) return false;
  return true;
}
function search(layer,previous,weightAbove,costAbove,squareAbove) {
  if (layer===1) {
    const support=108-weightAbove, q=squareAbove+support;
    if (support<Math.max(previous,30)||costAbove+7>41||q<432) return;
    threshold[1]=support;
    if(admissible(support)) (answers[q]??=[]).push(threshold.slice(1));
    return;
  }
  for(let size=previous;weightAbove+(layer-1)*size+Math.max(30,size)<=108;++size) {
    const r=leastRank(size,layer*size+weightAbove);
    if(r>7||costAbove+(layer-1)*r+7>41) continue;
    threshold[layer]=size;
    search(layer-1,size,weightAbove+size,costAbove+r,squareAbove+(2*layer-1)*size);
  }
}
search(12,0,0,0,0);

function chooseTwo(n) { return n*(n-1)/2; }
function balanced(groups, incidences) {
  if (incidences<0 || incidences>4*groups) return Infinity;
  if (groups===0) return 0;
  const q=Math.floor(incidences/groups);
  return groups*chooseTwo(q)+(incidences%groups)*q;
}
function weightsOf(layers) {
  const weights=[];
  for(let w=12;w>=1;--w) {
    const count=layers[w-1]-(layers[w]||0);
    for(let i=0;i<count;++i) weights.push(w);
  }
  while(weights.length<112) weights.push(0);
  return weights;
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
const profiles={};
for(const [q,list] of Object.entries(answers)) {
  const survivors=list.filter(layers=>{
    const ws=weightsOf(layers);
    return neighborBounds(ws) && allStars(ws);
  });
  if(survivors.length) profiles[q]=survivors;
}
const last=[38,28,27,7,1,1,1,1,1,1,1,1];
if(JSON.stringify(profiles[434])!==JSON.stringify([last]) || Math.max(...Object.keys(profiles).map(Number))!==434) throw Error('upper-end profile changed');
if(balanced(109,273)!==219 || balanced(109,353)!==405) throw Error('support calculation');
const totalPairs=chooseTwo(109),maximum=432;
const intersecting=(9*maximum+324)/2;
console.log(JSON.stringify({shorts:112,hosts:109,positive_support_lower:30,
  seven_short_weight_upper:41,profiles_after_star_and_neighbor_tests:profiles,
  excluded_profile_434:{remaining_positive_vertices:37,off_pencil_blocks:72,heavy:6,light:10,middle:21,heavy_pair_blocks:15,one_heavy_blocks:42,middle_only_blocks:15,middle_pairs_required:42*3+15*6,middle_pairs_available:chooseTwo(21)},
  squared_weight_upper:maximum,intersecting_host_pairs_upper:intersecting,
  disjoint_host_pairs_lower:totalPairs-intersecting},null,2));
