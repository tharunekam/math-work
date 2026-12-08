'use strict';
const {S,int,plus,neg,minus,frac,twice,over,radical}=require('./six-higher-model-nine-real-census.js');
const {zbar,square,divide,dist}=require('./six-higher-model-one-real-intervals.js');
const {coloring}=require('./five-high-models/real-hosts.js'),{physicalBatch}=require('./five-high-models/physical-intervals.js'),{antipodalCore}=require('./five-circular-eight-antipodal-core.js');
function geometry(model,T){const c=frac(T,2n),s=radical(minus(int(1),square(c))),U=[c,s],O=[int(1),int(0)],M=[int(-1),int(0)],Q=[neg(c),s];return (W,B,ids)=>{if(!s||s[0]<=0n)return {};const H=[int(4),dist(U,Q),dist(O,Q),dist(O,U),dist(O,W),dist(M,W),dist(U,W),dist(Q,W)],pins=[O,M,U,Q,W],pts=[];
 function add(p,known,axis=0){const d=pins.map(q=>dist(p,q));if(known.some(([i,k])=>!over(d[i],H[k]))||d.some(v=>!H.some(h=>over(v,h))))return;pts.push({p,f:int(0),axis});}
 for(const id of ids){const [a,b,k,l]=B.records[id].word,x=frac(minus(H[b],H[a]),4n),y=divide(minus(plus(H[a],H[b]),plus(H[k],H[l])),twice(twice(s)));
 add([x,y],[[0,a],[1,b],[2,k],[3,l]]);add([neg(x),y],[[0,b],[1,a],[2,l],[3,k]]);}
 const head=coloring(pts,H,[]);if(head<8)return {upper:head+4};for(let a=0;a<8;a++)for(let b=0;b<8;b++)if(a!==b)add([int(0),divide(minus(H[a],H[b]),twice(s))],[[0,a],[2,b]],1);const center=H.some(h=>over(h,int(1)))?1:0;return {upper:Math.min(head+4,coloring(pts,H,[1])+center)};};}
function gradeAntipodal(hosts,fields,maxDepth=32){const rows=fields.map(r=>({i:r.index,scale:r.scale,survivor:r.joined.filter(q=>q.atoms.length||q.wild.length>=4)}));return physicalBatch(0,hosts.map(q=>({realBoxes:q.realRoots.map(t=>t.join(','))})),rows,maxDepth,{bank:antipodalCore(),min:4,geometry});}
module.exports={geometry,gradeAntipodal};