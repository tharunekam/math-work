export function testJointMarkedSum(g3, M, physical, t, branchFacts, rowFacts, parentFragments, plane0){
 const {N,add,sub,rep,opp}=g3,d=765,axes=t?[d,rep[add(d,t)],rep[sub(d,t)]]:[d];
 const bad=axes.find(q=>g3.D[q]>=0&&g3.D[q]!==t||!(M[(N*q+t)>>3]&(1<<((N*q+t)&7))));if(bad!==undefined)return{t,kind:'chosen host excludes signed family',bad};
 const yes=[...branchFacts.added_members,...rowFacts.extra_members],no=[...branchFacts.extra_exteriors,...rowFacts.extra_exteriors],P=physical.slice(2*N,3*N);
 for(const x of yes){if(P[x]===2||no.includes(x))return{t,kind:'opposite marked memberships',point:x};P[x]=1;}
 for(const x of no){if(P[x]===1)return {t,kind:'opposite marked memberships',point:x};P[x]=2;}
 const D=new Int16Array(g3.D);for(const q of axes)D[q]=D[opp[q]]=t;const g={...g3,D},w=previousMandatoryOverflow(g,parentFragments);if(w)return{t,kind:'inherited 28',w};
 const q=surveyMarkedPeriodConsequences(g,P,plane0,M,true,[0],0)[0];if(q.conflict)return{t,kind:'marked',w:q.conflict,trace:q.trace};
 const tr=exhaustClosedTriangles(g);if(tr.witnesses.length)return{t,kind:'triangle',w:tr.witnesses[0]};
 const ph=new Uint8Array(physical);ph.set(P,2*N);const local=isolatedFragmentObstruction(g,D,ph,g.hosts);if(local)return{t,kind:'physical',w:local};
 const first=makeSeedFragments(g,plane0,5);if(first.direct)throw Error('missing first-order overflow');const levels=[first.hulls],rounds=[];
 for(let k=0;k<4;k++){const r=growMandatoryFragments(g,levels[k]);rounds.push(r.stats);if(r.witness){
  function expand(l,j){const node=levels[l][j];if(node.source.kind!=='refined')return node;return{P:node.P,base:expand(l-1,node.source.base),operations:node.source.operations.map(v=>v.kind==='glue'?{...v,donor:expand(l-1,v.fragment)}:v)};}
  const proof={type:'glue',base:expand(k,r.witness.base),operations:r.witness.operations.map(v=>v.kind==='glue'?{...v,donor:expand(k,v.fragment)}:v),points:r.witness.points};
  return {t,kind:'translated 28',proof,independent:verifyPhysicalSeedCertificate(g,plane0,proof)};
 }if(!r.stats.added_points)break;levels.push(r.refined);}
 return {t,kind:'bounded unresolved',members:q.all_members,extra_exteriors:q.all_exterior.filter(x=>P[x]!==2),rounds};
}
