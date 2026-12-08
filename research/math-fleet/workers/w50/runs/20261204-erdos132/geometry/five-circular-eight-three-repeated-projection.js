'use strict';
const {repeatedMovingRecords}=require('./five-circular-eight-three-repeated-moving.js'),{onlyNondegenerate,commonProjection}=require('./six-higher-model-three-step-projection.js');
function repeatKernel(recordsFor=repeatedMovingRecords){const B=recordsFor(),K=B.K,disc=K.D.slice(),P=[[1,0],[-1,0],[0,1],[0,-1]],two=K.add(K.one,K.one);for(let i=0;i<4;i++)for(let j=0;j<i;j++)disc.push(K.sub(K.D[i],K.D[j]));
 function build(word){const z=B.build(word),jl=K.mul(z.J,z.L),J2=K.mul(z.J,z.J),L2=K.mul(z.L,z.L),moving=P.map(([x,y])=>K.sub(K.mul(two,jl),K.add(K.mon(J2,-x,-y),K.mon(L2,x,y)))),forbidden=z.forbidden.slice();
 for(let i=0;i<4;i++){forbidden.push(moving[i]);for(const h of K.D)forbidden.push(K.sub(moving[i],K.mul(jl,h)));for(let j=0;j<i;j++)forbidden.push(K.sub(moving[i],moving[j]));}
 return {...z,forbidden};}
 function seed(id){const z=build(B.records[id].word),guards=[z.off,...disc,...z.forbidden];if(guards.some(t=>!t.size))return [];if(!z.r.size)throw Error('identically zero observer norm');return onlyNondegenerate(K.rect(z.r),guards.map(K.rect));}
 function project(id){const z=build(B.records[id].word),r=seed(id);if(!r.length)return {id,polys:[]};const opts=z.options.filter(g=>g.every(f=>f.size)).map(group=>group.map(K.rect));const polys=commonProjection(r,opts,[1,2,4],true);return polys===null?{id,wild:true}:{id,polys};}
 return {...B,build,seed,project};}
module.exports={repeatKernel};
if(require.main===module)console.log(JSON.stringify(repeatKernel().project(Number(process.argv[2]))));
