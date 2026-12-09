'use strict';
const {add,sub,mul,square,primitive,quotient,radical,key,q,one,anchors,palette}=require('./polynomial.js');
function gradeGeneric(data){
 const generic=data.generic.map(p=>p.map(a=>a.map(BigInt)));
 const sites=anchors().map(([x,y])=>[x,y,one]).concat(generic),labels=palette();
 const distances=new Map();
 function canonical(v,d){let f=d;for(const u of v){let a=u,b=f;while(b)[a,b]=[b,a%b];f=a<0n?-a:a;}return [v.map(x=>x/f),d/f];}
 function id(v,d){const [a,b]=canonical(v,d),key=a.join(',')+'/'+b; if(!distances.has(key))distances.set(key,{id:distances.size,a,b});return distances.get(key).id;}
 const ds=sites.map(([x,y,h],j)=>sites.slice(0,j).map(([z,w,k])=>{
  if(h.length!==1||k.length!==1)throw Error('nonconstant denominator');
  return id(q(sub(mul(x,k),mul(z,h)),sub(mul(y,k),mul(w,h))),(h[0]*k[0])**2n);
 }));
 const buckets=[...distances.values()],ids=new Set(labels.map(v=>id(v,1n)));
 if(ids.size!==6||buckets.length!==distances.size)throw Error('core binding');
 const exceptions=new Map();
 for(const f of data.supports)exceptions.set(f.join(','),f);
 const seen=new Set(), selected=sites.slice(0,9).map((_,i)=>i);
 let frontier=0,max=9,accepted=0;
 function collision(x,y){if(x>y)[x,y]=[y,x];let tag=x+','+y;if(seen.has(tag))return;seen.add(tag);
   const p=buckets[x],r=buckets[y],f=primitive(sub(p.a.map(v=>v*r.b),r.a.map(v=>v*p.b)));
   if(f.length>1)exceptions.set(key(f),f.map(String));}
 function visit(start,colors){
  accepted++;max=Math.max(max,selected.length);
  for(let j=start;j<sites.length;j++){
   const next=new Set(colors);for(const i of selected)next.add(ds[j][i]);
   if(next.size<=9){selected.push(j);visit(j+1,next);selected.pop();}
   else {frontier++;const novel=[...next].filter(c=>!ids.has(c)).slice(0,4);
     for(let i=0;i<4;i++)for(const k of [...ids,...novel.slice(0,i)])collision(novel[i],k);}
  }
 }
 visit(9,ids);
 return {genericSites:sites.length-9,distinctLabels:distances.size,max,accepted,frontier,exceptionalPolynomials:[...exceptions.values()]};
}
function divisors(n){n=n<0n?-n:n;const out=[];for(let i=1n;i*i<=n;i++)if(n%i===0n){out.push(i);if(i*i!==n)out.push(n/i);}return out;}
function factorSmall(raw){
 const f=radical(raw);
 if(f.length<=2)return f.length===2?[f]:[];
 function tryFactor(g){try{const h=quotient(f,g);return [...factorSmall(g),...factorSmall(h)];}catch(e){if(!/inexact|nonintegral/.test(String(e)))throw e;return null;}}
 if(!f[0])return tryFactor([0n,1n]);
 for(const a of divisors(f.at(-1)))for(const d of divisors(f[0]))for(const c of [d,-d]){
  const g=primitive([c,a]),h=tryFactor(g);if(h)return h;
 }
 if(f.length===5){
   const atOne=f.reduce((a,b)=>a+b,0n);if(!atOne)throw Error('missed rational root');
   for(const a of divisors(f[4]))for(const d of divisors(f[0]))for(const c of [d,-d])
    for(const v of divisors(atOne))for(const s of [v,-v]){
     const h=tryFactor(primitive([c,s-a-c,a]));if(h)return h;
    }
 }else if(f.length>5)throw Error('unsupported degree');
 return [f];
}
function factors(data){
 const g=gradeGeneric(data),allowed=new Map(),B=data.forbidden.map(BigInt);
 const {gcd}=require('./polynomial.js');
 for(const poly of g.exceptionalPolynomials){const f=radical(poly.map(BigInt));const clean=quotient(f,gcd(f,B));
   for(const h of factorSmall(clean))allowed.set(key(h),h.map(String));}
 delete g.exceptionalPolynomials;return {...g,factors:[...allowed.values()]};
}
module.exports={gradeGeneric,factors,factorSmall};
if(require.main===module){
 const d=require('./single-site-supports.json');console.log(JSON.stringify(factors(d)));
}
