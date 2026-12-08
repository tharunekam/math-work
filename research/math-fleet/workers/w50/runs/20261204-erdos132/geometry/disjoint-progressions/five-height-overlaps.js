/* Retain every root of degree at least four that could merge enough generic palette labels.
   A possible common root of degree d requires a rational gcd of degree at least d.
   Overmerging all such coincidences gives a rigorous upper bound, without factoring. */
'use strict';
const {supports}=require('./five-height-norms.js');
const {grade:bankGrade}=require('./five-height-generic.js');
const {gcdZ}=require('../six-higher-model-nine-projection.js');
const {unions}=require('./four-color-bank-cliques.js');
const prime=65521;
function inv(x){let p=prime-2,r=1;while(p){if(p%2)r=(r*x)%prime;x=(x*x)%prime;p=Math.floor(p/2);}return r;}
function modGcd(a,b){a=a.slice();b=b.slice();while(b.length){const h=inv(b.at(-1));while(a.length>=b.length){
 const t=(a.at(-1)*h)%prime,shift=a.length-b.length;for(let i=0;i<b.length;i++)a[i+shift]=(a[i+shift]+(prime-((t*b[i])%prime)))%prime;
 while(a.length&&!a.at(-1))a.pop();}[a,b]=[b,a];}return a.length-1;}
function grade(h,minDegree=4){
 const sites=bankGrade(h,true).sites,out=supports(h,sites,true),keys=out.keys,idx=new Map(keys.map((x,i)=>[x,i]));
 const polys=out.polynomials.map(p=>p.map(BigInt)).filter(p=>p.length>minDegree),mods=polys.map(p=>p.map(x=>Number((x%BigInt(prime)+BigInt(prime))%BigInt(prime))));
 const pairs=polys.map(p=>out.pairs.get(p.join())),merge=polys.map((_,i)=>[i]);
 for(let i=0;i<polys.length;i++)for(let j=0;j<i;j++){
  if(mods[i].at(-1)&&mods[j].at(-1)&&modGcd(mods[i],mods[j])<minDegree)continue;
  if(gcdZ(polys[i],polys[j]).length>minDegree){merge[i].push(j);merge[j].push(i);}
 }
 const data=sites.map(z=>z.fresh.map(x=>idx.get(x))),old=[...out.old].map(x=>idx.get(x)),survive=[];
 const summary={};
 for(let k=0;k<polys.length;k++){
  const parent=keys.map((_,i)=>i);function rep(i){while(parent[i]!==i){parent[i]=parent[parent[i]];i=parent[i];}return i;}
  for(const cut of merge[k])for(const [i,j] of pairs[cut])parent[rep(i)]=rep(j);
  const known=new Set(old.map(rep));if(known.size!==old.length){/* Overmerging may conflate base colors at different factors. Keep every possible board by ignoring duplicate base names. */}
  const ms=data.map(x=>[...new Set(x.map(rep))].filter(y=>!known.has(y)).sort((a,b)=>a-b));
  const unique=[...new Map(ms.map(x=>[x.join(),x])).values()],U=unions(unique,3);let n=0;
  for(const u of U)n=Math.max(n,ms.filter(row=>row.every(i=>u.includes(i))).length);
  summary[n]=(summary[n]||0)+1;if(n>=(h?11:8))survive.push({polynomial:polys[k].map(String),bankUpper:n});
 }
 return {h,minDegree,polynomials:polys.length,summary,survive};
}
module.exports={modGcd,grade};
if(require.main===module)for(const h of [0,1])console.log(JSON.stringify(grade(h)));
