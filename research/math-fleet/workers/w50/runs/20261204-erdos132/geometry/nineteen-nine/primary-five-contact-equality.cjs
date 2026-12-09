'use strict';
const {contactPairs} = require('./primary-cap-contact-pairs.cjs');
const {separationWitness} = require('./primary-endpoint-minimum-gap.cjs');

// The caller supplies the complete primary endpoint set of a nineteen-site,
// nine-distance configuration with at most one rare distance.
function primaryFiveContactEquality(n, diameters, rankCount=9) {
  if (n!==12 || rankCount!==9) throw Error('twelve primary endpoints and nine ranks required');
  const cap=contactPairs(n,diameters), witness=separationWitness(n,diameters);
  const active=diameters.length===11 && cap.noncommon===2 && Boolean(witness);
  const edge=Array.from({length:n},()=>[]);
  let serial=0;
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)edge[a][b]=edge[b][a]=serial++;
  const groups=new Map();
  if(active)for(const {pair,common} of cap.allowed){
    if(!common)continue;
    const [a,b]=pair, center=witness.neighbors[a].find(v=>witness.neighbors[b].includes(v));
    if(!groups.has(center))groups.set(center,[]);
    groups.get(center).push(edge[a][b]);
  }
  const commonEdges=[...groups.values()].flat();
  function step(domains){
    if(domains.length!==66)throw Error('incorrect endpoint domain count');
    if(!active || domains.filter(mask=>mask&128).length!==5)return {ok:true,changed:false};
    let changed=false;
    // The H=5 equality case supplies five common-mate outsiders. Their short
    // mate distances are the single global length absent from the old set.
    for(let index=0;index<domains.length;index++){
      const next=domains[index]&~1;
      if(!next)return {ok:false,rule:'five-contact-minimum-rank'};
      if(next!==domains[index]){domains[index]=next;changed=true;}
    }
    const supports=[];
    for(let rank=2;rank<=128;rank<<=1){
      const centers=[];
      for(const indices of groups.values()){
        const choices=indices.filter(index=>domains[index]&rank);
        if(choices.length)centers.push(choices);
      }
      if(centers.length<5)continue;
      const mandatory=new Set();
      if(centers.length===5)for(const choices of centers)if(choices.length===1)mandatory.add(choices[0]);
      supports.push({rank,mandatory});
    }
    if(!supports.length)return {ok:false,rule:'five-common-contact-chords'};
    for(const index of commonEdges){
      let allowed=0;
      for(const support of supports){
        allowed|=support.mandatory.has(index)?support.rank:domains[index];
      }
      const next=domains[index]&allowed;
      if(!next)return {ok:false,rule:'five-common-contact-chords'};
      if(next!==domains[index]){domains[index]=next;changed=true;}
    }
    return {ok:true,changed};
  }
  step.active=active;
  step.groups=[...groups].map(([center,indices])=>({center,indices}));
  return step;
}
module.exports={primaryFiveContactEquality};
