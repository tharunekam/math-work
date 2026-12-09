'use strict';
const {tenFields,gradeField}=require('./ten-core-seven-to-nineteen-nine.cjs');
const {reducePalette}=require('./seven-endpoint-six-distance.cjs');
const {candidates}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {verifyFibers,field}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');

function higherClique(pattern,record) {
  const K=field(record.f),labels=record.lengths.map(x=>K.coefficients(x));
  if(labels.some((x,i)=>K.isZero(x)||labels.slice(0,i).some(y=>K.eq(x,y))))return {empty:'coincident palette'};
  let prime=1009;
  for(let attempt=0;attempt<40;attempt++){
    let c;
    try{c=candidates(pattern,record,prime,8);}
    catch(error){
      if(error.message==='bad Gram placement')return {empty:'nonplanar Gram palette'};
      if(!/degenerate template|singular modular/.test(error.message))throw error;
      prime+=100;continue;
    }
    let proof;
    try{proof=verifyFibers(pattern,record,c,true);}
    catch(error){
      if(!/collid|accidental|collapse|residue mismatch/.test(error.message))throw error;
      prime=c.p+2;continue;
    }
    const old=new Set(c.labels), groups=new Map();
    for(const observer of c.nonpins){
      if(observer.fresh.length!==1)continue;
      const value=observer.fresh[0];
      if(!groups.has(value))groups.set(value,[]);
      groups.get(value).push(observer.x);
    }
    let maximum=0, witness=null;
    for(const [fresh,points]of groups){
      const matches=(i,j)=>{const s=c.dist(points[i],points[j]);return s===fresh||old.has(s);};
      function search(available,chosen){
        maximum=Math.max(maximum,chosen.length);
        if(chosen.length===5){witness={fresh,points:chosen.map(i=>points[i])};return;}
        for(let i=0;i<available.length&&!witness;i++){
          if(chosen.length+available.length-i<=maximum)break;
          const k=available[i],next=available.slice(i+1).filter(j=>matches(k,j));
          search(next,[...chosen,k]);
        }
      }
      search(points.map((_,i)=>i),[]);
      if(witness)break;
    }
    return {p:c.p,z:c.z,generators:proof.checkedGenerators,individual:[...groups.values()].reduce((t,v)=>t+v.length,0),
      maximumThroughFourteen:9+maximum,witness};
  }
  return {open:'no faithful reduction in first forty trials'};
}
function gradeNine(word){
  if(!/^[0-6]{36}$/.test(word)||new Set(word).size!==7)throw Error('nine sites and seven colors required');
  const pattern=Array.from(word,Number);let h;
  try{h=tenFields(pattern,true);}catch(error){return {word,open:error.message};}
  if(!h.spec)return {word,...h};
  const grades=h.factors.map(f=>{const rec=reducePalette(f,h.spec.polys),atFourteen=higherClique(pattern,rec);
    return atFourteen.witness?{f,atFourteen,atNineteen:gradeField(pattern,rec,1)}:{f,atFourteen};});
  return {word,rounds:h.rounds,rank:h.rank,polynomial:h.spec.f,grades};
}
module.exports={higherClique,gradeNine};
if(require.main===module)console.log(JSON.stringify(gradeNine(process.argv[2])));
