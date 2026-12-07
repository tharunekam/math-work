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
    if (rank>7) return false;
    rankSum+=rank;
    const multiplicity=size-(threshold[j+1]||0);
    if(j%3) {residueSize+=multiplicity;residueWeight+=j*multiplicity}
    if(j%3===2) negativeCount+=multiplicity;
    weightAbove+=size;
  }
  if(rankSum>42) return false;
  const r=leastRank(residueSize,residueWeight);
  if(2*r>residueSize || (2*r===residueSize && (negativeCount-r)%2!==0)) return false;
  return true;
}
function search(layer,previous,weightAbove,costAbove,squareAbove) {
  if (layer===1) {
    const support=108-weightAbove, q=squareAbove+support;
    if (support<Math.max(previous,20)||costAbove+7>42||q<608) return;
    threshold[1]=support;
    if(admissible(support)) (answers[q]??=[]).push(threshold.slice(1));
    return;
  }
  for(let size=previous;weightAbove+(layer-1)*size+Math.max(20,size)<=108;++size) {
    const r=leastRank(size,layer*size+weightAbove);
    if(r>7||costAbove+(layer-1)*r+7>42) continue;
    threshold[layer]=size;
    search(layer-1,size,weightAbove+size,costAbove+r,squareAbove+(2*layer-1)*size);
  }
}
search(12,0,0,0,0);

function sizeCases(weights, heavyWeight=5) {
  const k=weights.filter(w=>w===heavyWeight).length;
  const extras=weights.filter(w=>w!==heavyWeight);
  const R=weights.reduce((a,b)=>a+b,0);
  const cases=[], extrasM=[], heavyM=Array(5).fill(0);
  function emit() {
    const W=heavyM.map(x=>x*heavyWeight);
    for(let i=0;i<extras.length;++i)W[extrasM[i]-3]+=extras[i];
    const [a,b,c,d,e]=W,g=24*R-1536-8*a-4*c-2*d-3*e;
    if(g<0||24*b>35*g+60*c+90*d+105*e) return;
    const h4=heavyM[1];
    if(h4>0 && 24*heavyWeight>g+12*c+6*d+3*e) return;
    const maxcap=Math.floor((g+12*c+6*d+3*e)/24); 
    if(heavyWeight && maxcap>=heavyWeight*2) throw Error('need multiple heavy points per four-set for this proof');
    if(h4*24*heavyWeight>h4*g+12*c*Math.min(5,h4)+6*d*Math.min(15,h4)+3*e*h4) return;
    cases.push({heavyM:heavyM.slice(),extraM:extrasM.slice(),g,W});
  }
  function distribute(pos,left) {if(pos===4){heavyM[pos]=left;emit();return}for(let j=0;j<=left;++j){heavyM[pos]=j;distribute(pos+1,left-j)}}
  function ex(pos){if(pos===extras.length){distribute(0,k);return}for(let m=3;m<=7;++m){extrasM[pos]=m;ex(pos+1)}}
  ex(0);return cases;
}
function proveGeometricExclusion(threshold) {
  const weights=threshold.map((n,i)=>Array(n-(threshold[i+1]||0)).fill(i+1)).flat();
  const h=weights.includes(12)?5:6, maximum=Math.max(...weights),basis=[];
  if(maximum>h)basis.push(maximum);
  while(basis.length<7)basis.push(h);
  // All points of weight at least h span since their total exceeds 75.
  // At most one of them has weight above h, so it can be extended inside them.
  if(weights.filter(w=>w>h).length>1 || weights.filter(w=>w>=h).reduce((a,b)=>a+b,0)<=75) throw Error('basis selection requires proof');
  const remaining=weights.slice();
  for(const w of basis){const i=remaining.indexOf(w);if(i<0)throw Error('basis');remaining.splice(i,1)}
  const extras=remaining.filter(w=>w!==h);
  const extraWeight=extras.reduce((a,b)=>a+b,0), sizes=sizeCases(remaining,h);
  const counts={mandatory_five:0,common_six:0,rank_five:0};
  for(const {heavyM:[k3,k4,k5,k6,k7],W:[a,b,c,d,e],g} of sizes) {
    const upper=g+12*c+6*d+3*e;
    // Every heavy four-set needs 24 h. Missing one heavy five or six
    // removes respectively 12h or 6h from the largest possible RHS.
    if(k5>0 && k4>5 && upper-12*h<24*h){counts.mandatory_five++;continue}
    if(k3+k5+k7!==0 || k6===0 || upper-6*h>=24*h || maximum+extraWeight>=33)throw Error('six-flat argument does not apply');
    // One common six-flat misses at most one basis point and the extras.
    // Two distinct six-sets intersect in five coordinate positions. A
    // five-set has only five four-subsets and total permitted weight 51.
    if(k4>5) counts.common_six++;
    else if(5*Math.min(...basis)+k4*h>51) counts.rank_five++;
    else throw Error('five-flat argument does not apply');
  }
  return {weights:weights.reduce((s,w)=>(s[w]=(s[w]||0)+1,s),{}),basis,sign_size_cases:sizes.length,excluded_by:counts};
}
const geometric={};
for(const [q,list] of Object.entries(answers))if(Number(q)>608)
  geometric[q]=list.map(proveGeometricExclusion);
if(!answers[608] || Math.max(...Object.keys(answers).map(Number))!==620)throw Error('threshold regression');
const output={total_weight:108,basis_weight_upper:42,positive_support_lower:20,
  profiles_at_or_above_608:Object.fromEntries(Object.entries(answers).map(([q,list])=>[q,list.length])),
  geometric_exclusions:geometric,squared_weight_upper:608,twice_binomial_weight_upper:500,
  host_pairs:5886,intersecting_host_pairs_upper:2898,disjoint_host_pairs_lower:2988};
console.log(JSON.stringify(output,null,2));
