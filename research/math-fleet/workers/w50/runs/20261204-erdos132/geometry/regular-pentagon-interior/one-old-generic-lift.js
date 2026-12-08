'use strict';
// Lift every surviving split-field three-pin description to its exact dihedral site.
// On an axial surviving branch, the old constant equation has roots 1 and T-1.
function verifyOneOldProbe(K,ker,r){
 const by=new Map(),pp=r.p,g=r.g,mod=x=>(x%pp+pp)%pp,X=[2,g,mod(-1-g),mod(-1-g),g],Y=[0,1,g,mod(-g),pp-1],T=[2,g,mod(-1-g)],map3=(v,id)=>v.labels[id[1]]===id[4]&&v.labels[id[2]]===id[5]&&v.labels[id[3]]===id[6];
 for(const [i,site] of r.points.entries()){
  const hits=new Set();for(const id of site.ids){switch(id[0]){
  case 'anchor':hits.add(id[1]<5?'pin'+id[1]:'orbit0,1');break;
  case 'center':hits.add('center');break;
  case 'three':{const a=ker.maps.filter(v=>map3(v,id));if(a.length!==1)throw Error('unidentified three-spoke description');hits.add(a[0].kind==='pin'?'pin'+a[0].i:'orbit'+[a[0].a,a[0].b]);break;}
  case 'axis':{const [,axis,j,h]=id;if(h>1||site.x[0]!==X[axis]||site.x[1]!==Y[axis]||mod(T[j]-2)===0)throw Error('axial root is not the labelled unit pin');
   const target=K.times(K.C(4),K.minus(K.C(2),[K.C(2),K.X[1],K.X[2]][j]));if(K.minus(target,K.K[h][0]).some(Boolean))throw Error('axial root not identically one');hits.add('pin'+axis);break;}
  default:throw Error('unknown description');}}
  if(hits.size!==1)throw Error('two distinct generic sites merged on this probe');const tag=[...hits][0];if(by.has(tag))throw Error('repeated universal tag');by.set(tag,i);
 }
 if(by.size!==16||r.max>10)throw Error('generic observer pencil not bounded');return {hue:r.hue,parameter:r.t,descriptions:r.points.reduce((s,v)=>s+v.ids.length,0),positions:by.size,maximum:r.max};
}
module.exports={verifyOneOldProbe};
