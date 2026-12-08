'use strict';
const {modelZeroPencil}=require('../high-model-zero/pencil.js'),{records}=require('./observer-pencil.js');
const {onlyNondegenerate,commonProjection}=require('../six-higher-model-three-step-projection.js');
function bank(model){const out=records(model,modelZeroPencil),K=out.K,forbidden=K.D.map(K.rect);for(let i=0;i<7;i++)for(let j=0;j<i;j++)forbidden.push(K.rect(K.sub(K.D[i],K.D[j])));return {...out,forbidden,orders:model===0?[1,2,3,4,5]:[1,2,4]};}
function project(bundle,id){const {K,build,records,forbidden,orders}=bundle,z=build(records[id].word);
 const seed=onlyNondegenerate(K.rect(z.r),[...forbidden,K.rect(z.M),K.rect(z.off),K.rect(z.central)]);
 if(!seed.length)return [];
 return commonProjection(seed,z.options.map(group=>group.map(K.rect)),orders,true);
}
function shard(model,start,count){const b=bank(model),pool=new Map(),records=[];let wild=0;
 for(let i=start;i<Math.min(start+count,b.records.length);i++){
  const v=project(b,i);if(v===null){records.push(null);wild++;continue;}
  const labels=[];for(const p of v){const k=p.join();if(!pool.has(k))pool.set(k,{p,id:pool.size});labels.push(pool.get(k).id);}records.push(labels);
 }
 return {model,start,count:records.length,wild,pool:[...pool.values()].map(q=>q.p),records};
}
if(require.main===module)console.log(JSON.stringify(shard(...process.argv.slice(2).map(Number))));
module.exports={bank,project,shard};