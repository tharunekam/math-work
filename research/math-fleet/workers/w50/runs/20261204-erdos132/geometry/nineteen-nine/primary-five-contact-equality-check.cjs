'use strict';
const {graphOrbits,coverAtMost} = require('./diameter-blocks.cjs');
const {primaryFiveContactEquality} = require('./primary-five-contact-equality.cjs');

function run(){
 const graphs=graphOrbits(12,9,11),histogram={},active=[],passed=[];
 let witnesses=0,relaxedWitnesses=0,zeroSupportChecks=0,inactiveChecks=0;
 const pairs=[];for(let a=0;a<12;a++)for(let b=a+1;b<12;b++)pairs.push([a,b]);
 for(let i=0;i<graphs.length;i++){
  if(coverAtMost(graphs[i],5))continue;
  const check=primaryFiveContactEquality(12,graphs[i]);
  const D=new Set(graphs[i].map(([a,b])=>pairs.findIndex(([c,d])=>a===c&&b===d)));
  const available=pairs.flatMap((_,j)=>D.has(j)?[]:[j]);
  if(!check.active){
   const domains=pairs.map((_,j)=>D.has(j)?256:1);
   for(const j of available.slice(0,5))domains[j]=128;
   const before=domains.join(','),r=check(domains);
   if(!r.ok||r.changed||domains.join(',')!==before)throw Error('inactive diagram changed');
   inactiveChecks++;continue;
  }
  active.push(i);
  function selectedGroups(at,chosen){
   if(chosen.length<5){
    for(let j=at;j<=check.groups.length-5+chosen.length;j++){
     chosen.push(check.groups[j]);selectedGroups(j+1,chosen);chosen.pop();
    }
    return;
   }
   for(const variant of [0,1]){
    const witness=chosen.map(group=>group.indices[variant?group.indices.length-1:0]);
    for(let rank=2;rank<=128;rank<<=1){
     const truth=pairs.map((_,j)=>D.has(j)?256:2);
     for(const j of witness)truth[j]=rank;
     const longest=rank===128?witness:available.filter(j=>!witness.includes(j)).slice(0,5);
     for(const j of longest)truth[j]=128;
     const exact=truth.slice(),r=check(exact);
     if(!r.ok||exact.some((mask,j)=>!(mask&truth[j])))throw Error('exact grouped witness removed');
     witnesses++;
     const relaxed=truth.map((mask,j)=>D.has(j)||longest.includes(j)?mask:mask|1|((j%2)?42:84));
     const result=check(relaxed);
     if(!result.ok||relaxed.some((mask,j)=>!(mask&truth[j])))throw Error('relaxed grouped witness removed');
     relaxedWitnesses++;
    }
   }
  }
  selectedGroups(0,[]);
  const common=new Set(check.groups.flatMap(group=>group.indices));
  const outside=available.filter(j=>!common.has(j));
  const impossible=pairs.map((_,j)=>D.has(j)?256:2);
  check.groups.forEach((group,j)=>{for(const index of group.indices)impossible[index]=1<<(1+j%6);});
  for(const j of outside.slice(0,5))impossible[j]=128;
  const failed=check(impossible);
  if(failed.ok||failed.rule!=='five-common-contact-chords')throw Error('missing grouped support not rejected');
  zeroSupportChecks++;
  const wider=pairs.map((_,j)=>D.has(j)?256:1);
  for(const j of available.slice(0,6))wider[j]=128;
  const before=wider.join(','),r=check(wider);
  if(!r.ok||r.changed||wider.join(',')!==before)throw Error('H>5 scope changed');
  histogram[check.groups.length]=(histogram[check.groups.length]||0)+1;
  passed.push(i);
 }
 if(active.length!==10||inactiveChecks!==30)throw Error('incorrect active diagram census');
 const oldHost='235688653200235688653013478764023688860146787035688134670134023010';
 const host=primaryFiveContactEquality(12,graphs[748])([...oldHost].map(v=>1<<+v));
 if(host.ok||host.rule!=='five-contact-minimum-rank')throw Error('nine-color H5 host retained');
 return {active,centerCountHistogram:histogram,witnesses,relaxedWitnesses,zeroSupportChecks,inactiveChecks,
  oldNineColorHostRejected:host.rule,passed:true};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));
