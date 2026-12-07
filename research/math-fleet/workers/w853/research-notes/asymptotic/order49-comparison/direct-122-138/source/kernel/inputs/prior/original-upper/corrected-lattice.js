"use strict";
// Each row gives the original lattice certificate its lower/upper energies and the proved refinement.
function sections(n) {
 const grids=[[78,90],[92,106],[108,126],[128,146]];
 if(n===60)return [...grids,[148,194]].map(([a,b])=>[a,b,'basic']);
 if(n===59)return [...grids,[148,180]].map(([a,b])=>[a,b,'basic']).concat([182,184,186].map(e=>[e,e,'signed']));
 if(n===58)return [78,80,82,84,86,88,90].map(e=>[e,e,e===78||e===82?'signed-fine':'signed']).concat([...grids.slice(1),[148,164]].map(([a,b])=>[a,b,'basic']));
 throw Error('expected 58, 59 or 60');
}
function repairTemplate(s){
 const badD='mul(q(1,4),dumb(a,b,v),invN)',goodD='mul(dumb(a,b,v),invN)';
 const badZ='z=mul(min(rawF,mul(sqrtup(q(25587,1000)),rho)),power(vmax,2))',goodZ='z=mul(mul(sqrtup(q(25587,1000)),rho),power(vmax,2))';
 for(const [old,ok] of [[badD,goodD],[badZ,goodZ]]){
  if(s.split(old).length===2)s=s.replace(old,ok);
  if(s.includes(old)||s.split(ok).length!==2)throw Error('unexpected source while binding '+ok);
 }
 return s;
}
function verifyGroup(n,low,high,mode,get,medium,shape) {
 const pool=n===60?'60-60':'58-59',natural=get('../../arithmetic/natural-normalized-21-169.json').rows.find(v=>v.order===n),g=BigInt(natural.normalizedUpper),s=medium(pool,mode),q=s.q;
 const floor=q(shape.minimumRawOverlap,1e9),shells=[1700,2000,2400,2900,3500,4200,4800,5400];
 const degrees=mode==='signed-fine'?[11,12,13,14,10,9,8]:[12,13,14,10];
 function cell(L,K){
  const denom=n*n,lo=q(L,denom),hi=q(K,denom),z=shells.filter(v=>100000*L>=v*denom).at(-1);
  if(z===undefined)throw Error('missing energy grid');
  const p=get('variance-'+pool+'-'+z+'.json'),v=p.rows.find(a=>a.n===n),j=p.jointRows.find(a=>a.n===n);
  const br=v.breaks;if(j.qlo!==v.qlo||j.qhi!==v.qhi||v.unit!==1000000||j.unit!==v.unit||String(j.breaks)!==String(br)||br[0]!==0||br.at(-1)*10000<v.maxVariance||j.maxVariance!==v.maxVariance)throw Error('conditional price domain');
  if(100000*K>v.qhi*denom||100000*L<v.qlo*denom)return null;
  let least=Infinity,at=null;
  for(let i=1;i<br.length&&br[i-1]*10000<v.maxVariance;i++){
   const step=mode==='signed-fine'?1:br[i]-br[i-1];
   for(let a=br[i-1];a<br[i]&&a*10000<v.maxVariance;a+=step){
    const b=Math.min(a+step,br[i]);let best=0,degree=null;
    for(const d of degrees){
     const e=s.cell(n,d,floor,lo,hi,q(a,100),q(b,100),q(v.raw[i],1e6),q(j.raw[i],1e6)).endpoint;
     const rounded=Number(e[0]*10000000n/e[1]);if(!Number.isSafeInteger(rounded))throw Error('unsafe floor');
     if(rounded>best){best=rounded;degree=d;}if(BigInt(best)*100000n>g)break;
    }
    if(BigInt(best)*100000n<=g)return null;
    if(best<least){least=best;at=[a,b,degree];}
   }
  }
  return {n,L,K,lower:least,bin:at};
 }
 const proven=[];for(let L=low;L<=high;){let K=Math.min(high,L+4),res;while(K>=L){res=cell(L,K);if(res)break;K-=2;}if(!res)throw Error('unproved n='+n+' energy='+L);proven.push(res);L=K+2;}
 return {n,low,high,unit:10000000,proven};
}
module.exports={sections,repairTemplate,verifyGroup};
