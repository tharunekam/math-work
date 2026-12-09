'use strict';
const {field}=require('./pin-number-field.js');
function realCyclotomic(n){
 if(n<3||n%2===0)throw Error('odd order expected');
 const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0));
 const T=[[2],[0,1]];for(let j=2;j<=(n-1)/2;j++)T.push(add([0,...T[j-1]],T[j-2].map(x=>-x)));
 let p=T.slice(1).reduce(add,[1]);
 function divide(p,q){const r=p.slice(),out=Array(p.length-q.length+1).fill(0);for(let j=out.length-1;j>=0;j--){const c=r[j+q.length-1];out[j]=c;for(let k=0;k<q.length;k++)r[j+k]-=c*q[k];}if(r.some(Boolean))throw Error('nondivisor');return out;}
 for(let d=3;d<n;d+=2)if(n%d===0)p=divide(p,realCyclotomic(d));
 return p;
}
function observers(n,palette){
 const s=(n-1)/2,extra=palette-s,need=s+1-extra;if(extra<0||need<2||palette>=n)throw Error('insufficient angular calibration');
 const poly=realCyclotomic(n),F=field(poly.map(String)),{r,add,sub,mul,div,sq,eq,key}=F,T=[r(2),r([0,1])];for(let i=2;i<=s;i++)T.push(sub(mul(T[1],T[i-1]),T[i-2]));
 const old=T.slice(1).map(t=>sub(r(2),t)),values=new Set(old.map(key)),seen=new Set(),out=[];
 for(let j=0;j<=s;j++)for(let k=j+1;k<=s;k++)for(const u of old)for(const v of old)if(!eq(u,v)){
  const rho=div(sub(v,u),sub(T[j],T[k])),h=key(rho);if(seen.has(h))continue;seen.add(h);
  if(eq(rho,r(1)))continue;const norm=add(r(1),sq(rho)),spokes=T.map(t=>sub(norm,mul(rho,t))),newCount=spokes.filter(a=>!values.has(key(a))).length;
  if(newCount<=extra)out.push({rho:rho.map(String),fresh:newCount});
 }
 return {n,palette,extra,need,poly,trials:seen.size,observers:out};
}
module.exports={realCyclotomic,observers};if(require.main===module)console.log(JSON.stringify(observers(Number(process.argv[2]),Number(process.argv[3]))));
