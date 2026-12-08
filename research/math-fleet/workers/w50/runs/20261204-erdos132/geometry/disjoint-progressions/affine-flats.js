/* Exact affine equality flats of the thirteen distinct symbolic squared lengths.
   Variables are t=|v|^2,c=u.v,X=x.u,Y=x.v,H=|x|^2; |u|^2=1.
   Each array is [t,c,X,Y,H,1] (last entry is constant). */
'use strict';
function rows(){
 const a=[[0,0,0,0,0,1],[0,0,0,0,0,4],[1,0,0,0,0,0],[4,0,0,0,0,0]];
 for(const s of [-1,0,1])for(const q of [-1,0,1])a.push([q*q,-2*s*q,-2*s,2*q,1,s*s]);
 return a;
}
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){let c=a%b;a=b;b=c;}return a;}
function norm(a){let g=0;for(const x of a)g=gcd(g,x);if(!g)return a;if(a.find(x=>x)<0)g=-g;return a.map(x=>x/g);}
function eliminate(a,b,i){if(!a[i])return a;return norm(a.map((x,j)=>x*b[i]-b[j]*a[i]));}
function reduce(a,basis){for(const b of basis){const i=b.findIndex(x=>x);a=eliminate(a,b,i);}return a;}
function extend(basis,a){
 a=norm(reduce(a,basis));const i=a.findIndex(x=>x);if(i<0||i===5)return null;
 const out=basis.map(b=>eliminate(b,a,i));out.push(a);out.sort((a,b)=>a.findIndex(x=>x)-b.findIndex(x=>x));return out;
}
function spanKey(b){return b.map(r=>r.join(',')).join('|');}
function generate(maxRank=3){
 const a=rows(),H=new Map();
 for(let i=0;i<a.length;i++)for(let j=0;j<i;j++){
 const d=norm(a[i].map((x,k)=>x-a[j][k]));if(d.findIndex(x=>x)!==5)H.set(d.join(','),d);
 }
 const hp=[...H.values()];let level=[[]];const out=[];
 for(let r=0;r<=maxRank;r++){
  const next=new Map(),small=[];
  for(const basis of level){
   let tags=[],n=0;
   for(let i=0;i<a.length;i++){
    let j=0;for(;j<i;j++)if(reduce(a[i].map((x,k)=>x-a[j][k]),basis).every(x=>x===0))break;
    tags[i]=j===i?n++:tags[j];
   }
   if(n<=8&&!a.some(z=>reduce(z,basis).every(x=>x===0)))small.push({b:basis,n,w:tags.join('')});
   if(r<maxRank)for(const h of hp){const q=extend(basis,h);if(q)next.set(spanKey(q),q);}
  }
  out.push({r,flats:level.length,small});level=[...next.values()];
 }
 return {hyperplanes:hp.length,levels:out};
}
module.exports={rows,gcd,norm,reduce,extend,spanKey,generate};
if(require.main===module){const out=generate();for(const z of out.levels)console.log(z.r,z.flats,z.small.length);process.stdout.write(JSON.stringify(out)+'\n');}
