'use strict';
const {gg,cyclo,pg,pd,modp,mon}=require('./six-higher-eight-pin-curve-sieve.js');
const {divRows}=require('./six-higher-model-three-step-projection.js');
function characterLift(max=12,orders=18){const all=[];
 for(let a=-max;a<=max;a++)for(let b=1;b<=max;b++)if(gg(a,b)===1)for(let n=1;n<=orders;n++){const v=cyclo(n),m=v.length-1,Q=Array.from({length:b*m+1},()=>[]);for(let j=0;j<=m;j++)if(v[j]){const u=a*j-Math.min(0,a*m),row=Array(u+1).fill(0n);row[u]=BigInt(v[j]);Q[b*j]=row;}all.push({id:[a,b,n],p:Q});}
 const trim=p=>{while(p.length&&!p.at(-1))p.pop();return p;};let init=false;return {extract(word,H,U,mask,ev){if(!init){for(const t of all)t.mod=ev(t.p,37);init=true;}const ids=[];let rest=H,am=U;
 if(mask.length>1)for(const d of all){if(d.p.length>rest.length||d.p.length>d.mod.length||pg(d.mod,mask).length<2||pd(am,d.mod)[1].length)continue;
 const q=divRows(rest,d.p);if(q===null)continue;ids.push(d.id);rest=q;am=trim(pd(am,d.mod)[0]);while(rest.length>=d.p.length){const q=divRows(rest,d.p);if(q===null)break;rest=q;am=trim(pd(am,d.mod)[0]);}}
 const res=pg(mask,am);return {word,characters:ids,remainder:res.length>1?mon(res):[]};}};}
module.exports={characterLift};
if(require.main===module){const K=require('./five-circular-eight-three-observers.js').rankThreeObservers(),L=require('./five-circular-rank-three-projection.js'),A=L.rankThreeAlgebra(K),W=characterLift(),i=Number(process.argv[2]);console.log(JSON.stringify(L.curveWords(K,A,K.records[i],W)));}