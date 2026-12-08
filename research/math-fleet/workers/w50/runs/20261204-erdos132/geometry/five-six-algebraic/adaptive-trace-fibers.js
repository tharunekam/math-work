'use strict';
const {primeAlgebra}=require('./prime-polynomial.js');
const {scan,records}=require('./residue-scan.js');
function targeted(model,polys,factors,primes,limit=1000000){
 const B=records(model),index=new Map(),unresolved=new Set(polys.map((_,i)=>i)),results=[],chosen=[];
 for(const p of primes){const K=primeAlgebra(p),theta=[];for(let x=2;x<p-1;x++)if(x<=K.inv(x)){let t=1,small=false;for(let i=1;i<=30;i++){t=t*x%p;if(t===1){small=true;break;}}if(!small)theta.push([x,K.red(x+K.inv(x))]);}
  for(let id=0;id<polys.length;id++){const h=polys[id].map(x=>Number((BigInt(x)%BigInt(p)+BigInt(p))%BigInt(p)));for(const [x,v] of theta){let y=0;for(let k=h.length-1;k>=0;k--)y=(y*v+h[k])%p;if(!y){const key=p+','+x;if(!index.has(key))index.set(key,[]);index.get(key).push(id);}}}}
 for(let n=0;n<limit;n++){let best=null,score=0;for(const [key,ids] of index){const hits=ids.reduce((s,id)=>s+Number(unresolved.has(id)),0);if(hits>score){score=hits;best=key;}}if(!score)break;
  const [p,u]=best.split(',').map(Number),z=scan(model,factors,p,u,B),ids=index.get(best);index.delete(best);if(z.possible)continue;
  const hit=ids.filter(i=>unresolved.has(i));for(const i of hit)unresolved.delete(i);chosen.push({p,u,grade:z,ids:hit});}
 return {model,polys,primes,witnesses:chosen,remaining:[...unresolved]};}
module.exports={targeted};
if(require.main===module){const fs=require('fs'),[m,file,primeList,n,out]=process.argv.slice(2),r=targeted(Number(m),JSON.parse(fs.readFileSync(file)),require('./factors-'+m+'.json'),primeList.split(',').map(Number),Number(n));fs.writeFileSync(out,JSON.stringify(r)+'\n');}
