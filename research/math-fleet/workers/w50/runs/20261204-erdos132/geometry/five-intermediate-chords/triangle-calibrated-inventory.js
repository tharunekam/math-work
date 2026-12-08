'use strict';
const {angular,bank}=require('./calibrated-pair-lines.js');
const {simultaneousPairs}=require('./calibrated-generic-pairs.js');
const {diffZ,prodZ}=require('../six-higher-model-nine-projection.js');
function triangleCalibrationClasses(){
 const model='triangle',G=angular(model),B=bank(model);
 const words=[];
 for(let i=0;i<5;i++){
   words[i]=[];
   for(let j=0;j<5;j++){
     if(i===j)continue;
     const h=G.norm(diffZ(G.pins[i][0],G.pins[j][0]),diffZ(G.pins[i][1],G.pins[j][1]));
     const k=G.old.findIndex(x=>!diffZ(x,h).length);
     if(k<0)throw Error('unknown hue');
     words[i][j]=k;
   }
 }
 const group=[];
 for(const rot of [0,1,2])for(const reflection of [false,true]){
   const P=[0,1,2].map(i=>(rot+(reflection?3-i:i))%3).concat(reflection?[4,3]:[3,4]);
   const colors=[];
   for(let i=0;i<5;i++)for(let j=0;j<i;j++){
     const a=words[i][j],b=words[P[i]][P[j]];
     if(colors[a]!==undefined&&colors[a]!==b)throw Error('hue is not preserved by relabeling');
     colors[a]=b;
   }
   group.push({P,colors});
 }
 const normalize=tag=>{
   const [type,i,h,j,b]=tag;
   return type==='two'?(i<j?tag:[type,j,b,i,h]):[type,i,h,Math.min(j,b),Math.max(j,b)];
 };
 const ix=new Map(B.templates.map((T,i)=>[T.tag.join(),i]));
 const classes=new Map();
 for(const [i,S] of B.templates.entries()){
   const images=group.map(({P,colors:C})=>{
     const [t,a,h,b,c]=S.tag;
     const tag=t==='two'?[t,P[a],C[h],P[b],C[c]]:[t,P[a],C[h],P[b],P[c]];
     const k=ix.get(normalize(tag).join());
     if(k===undefined)throw Error('missing template image');
     return k;
   });
   const rep=Math.min(...images);
   if(!classes.has(rep))classes.set(rep,[]);
   classes.get(rep).push(i);
 }
 const results=[];
 for(const [seed,orbit] of classes){
   const g=simultaneousPairs({model,seed,wild:[]});
   results.push({seed,orbit,tag:B.templates[seed].tag,validBranches:g.branches.map(t=>t.validSeed)});
 }
 return {model,group,results};
}
module.exports={triangleCalibrationClasses};
if(require.main===module)console.log(JSON.stringify(triangleCalibrationClasses()));
