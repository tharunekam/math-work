"use strict";
const {visit}=require('./exact-energy-path');
const Z=1000000000n,F=1000001n,G=1000000n,U=1000n;
const floor=(x,d)=>x>=0n?x/d:-((-x+d-1n)/d),ceil=(x,d)=>-floor(-x,d);
function scales(n){
 const src=require('fs').readFileSync(require.resolve('./natural-schatten-tangents'),'utf8');
 const part=src.slice(src.indexOf('function approximate('),src.indexOf('const U='));
 return new Function(part+';return approximate(arguments[0]);')(n);
}
function gram(n){
 const A=scales(n),m=n-1,rows=[null],gram=Array.from({length:m},()=>Array(m).fill(0));
 function band(i,d){
  let sum=0n;if(i>=d)sum+=A[i]*A[i-d];if(i+d<n)sum+=A[i]*A[i+d];
  return [floor(U*sum*G*G,Z*Z*F*F),ceil(U*sum*F*F,Z*Z*G*G)];
 }
 for(let d=1;d<m;d++)rows[d]=A.map((_,i)=>{const x=band(i,d),y=band(i,d+1);return[x[0]-y[1],x[1]-y[0]];});
 for(let d=1;d<m;d++)for(let e=1;e<=d;e++){
  let v=0n;for(let i=0;i<n;i++){const [a,b]=rows[d][i],[c,f]=rows[e][i];v+=[a*c,a*f,b*c,b*f].reduce((x,y)=>x>y?x:y);}
  gram[d][e]=gram[e][d]=Number(v);if(!Number.isSafeInteger(Number(v)))throw Error('Gram scale');
 }
 const off=Array(m).fill(0),diagTwice=Array(m).fill(0);
 for(let d=1;d<m;d++)for(let e=1;e<m;e++)if(d!==e&&d+e!==m)off[d]=Math.max(off[d],gram[d][e]);
 for(let d=1;d<m;d++){const e=m-d;diagTwice[d]=2*(gram[d][d]-off[d]);
  if(e!==d)diagTwice[d]+=Math.max(0,2*gram[d][e]-off[d]-off[e]);}
 return {off,diagTwice,gram,unit:Number(U*U)};
}
function bound(n,L,g=gram(n),axis=null){
 const m=n-1;let r=0;while((r+1)*(r+2)<=L)r++;let v=Float64Array.of(0),pmax=0;
 const stats=visit(n,L,(i,keys,next,edges)=>{
  const z=new Float64Array(next.length);z.fill(-Infinity);const reward=new Float64Array(next.length),byMask=new Map();
  for(let id=0;id<next.length;id++){
   const mask=Math.floor(next[id]/(L+1));let a=byMask.get(mask);if(a===undefined){
    const b=Math.max(0,i-r);let p=b*(b+1)/2-i*(i+1)/2;
    for(let j=Math.max(1,i+1-r);j<=Math.min(m,i+r);j++)if(mask&(1<<(j-i-1+r)))p+=j;
    if(p<0||p>L/2)throw Error('primitive outside energy domain');pmax=Math.max(pmax,p);
    a=i===m?0:g.diagTwice[i]*p*p+L*g.off[i]*p;byMask.set(mask,a);
   }
   reward[id]=a;if(!Number.isSafeInteger(a)||Math.abs(a)*m>=Number.MAX_SAFE_INTEGER)throw Error('primitive score size');
  }
  for(let e=0;e<edges.length;e+=3){const src=edges[e],dst=edges[e+1],j=edges[e+2],w=axis?axis(i,j):0,t=v[src]+reward[dst]+w;
   if(t>z[dst])z[dst]=t;}
  v=z;
 });if(!Number.isSafeInteger(v[0])||stats.terminals!==1)throw Error('terminal score');
 return {n,L,twiceGramScore:v[0],denominator:String(2n*BigInt(n)**4n*BigInt(g.unit)),maximumPrimitive:pmax,stats};
}
module.exports={bound,gram};
if(require.main===module){const n=+process.argv[2],z=gram(n);console.log(JSON.stringify(process.argv.slice(3).map(L=>bound(n,+L,z))));}
