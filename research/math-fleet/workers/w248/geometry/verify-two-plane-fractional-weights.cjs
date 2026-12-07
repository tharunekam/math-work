'use strict';
function directedTwoPlaneWeights(n) {
 if(n<3||n%2!==1)throw Error('odd level');
 const mod=x=>(x%n+n)%n,pk=g=>g.reduce((k,x)=>k*n+x,0),neg=g=>g.map(x=>mod(-x)),proj=g=>Math.min(pk(g),pk(neg(g)));
 const S=([a,b,c,d])=>[b,mod(-a),d,mod(-c)],T=([a,b,c,d],e)=>[a,mod(b+e*a),c,mod(d+e*c)];
 const I=[1,0,0,1],id=pk(I),tab=new Map([[id,0]]),gs=[I],ds=[0];
 for(let k=0;k<gs.length;k++)for(const h of [S(gs[k]),neg(S(gs[k])),T(gs[k],1),T(gs[k],-1)]){
  const key=pk(h);if(tab.has(key))continue;tab.set(key,gs.length);gs.push(h);ds.push(ds[k]+1);
 }
 const D=g=>ds[tab.get(pk(g))],height=g=>Math.min(D(g),D(neg(g))),labels=new Map();let strictBlocks=0;
 for(let u=1;u<n;u++)for(const lambda of [-1,1])if(mod(u*u-lambda)===0){
  const z=[u,0,0,mod(lambda*u)];if(pk(z)!==proj(z)||proj(z)===id)continue;
  const r=height(z),A=S(z);if(height(A)!==r-1||height(T(z,1))!==r-1||height(T(z,-1))!==r-1)throw Error('block peak');
  for(const e of [-1,1])if(height(S(T(z,e)))!==r-2||height(T(S(z),e))!==r-2)throw Error('block middles');
  if(r-1<4)continue;strictBlocks++;
  const c=T(S(T(z,1)),1),e=T(S(T(z,1)),-1);
  if(Math.min(height(c),height(e))!==r-3)throw Error('missing upper family');
  labels.set(proj(A),height(c)===r-1?lambda:-lambda);
 }
 const mass=new Int16Array(gs.length);let sources=0,mixedPure=0,cyclicPure=0,lowerReserved=0,regular=0,peak=0;
 function add(g,weight,d){const j=tab.get(pk(g));if(ds[j]!==d-1)throw Error('wrong signed rank');mass[j]+=weight;peak=Math.max(peak,mass[j]);if(mass[j]>12)throw Error('overloaded '+[n,d,pk(g),mass[j]]);}
 const sel=g=>g[0]===g[3]||mod(g[0]+g[3])===0;
 for(let i=0;i<gs.length;i++){
  const x=gs[i],d=ds[i];if(d<4||!sel(x))continue;sources++;
  const [a,b,c,h]=x,pure=c===0&&a===h&&(a===1||a===n-1);
  if(pure){
   if(D(S(x))===d-1){add(S(x),12,d);mixedPure++;}
   else {if(a!==1||Math.min(b,n-b)!==d)throw Error('impure axis');add(T(x,b<=n/2?-1:1),12,d);cyclicPure++;}
   continue;
  }
  if(D(neg(x))!==d)throw Error('sign');
  if(b===0&&a===h&&(a===1||a===n-1)&&D(S(x))===d-1){add(S(x),12,d);lowerReserved++;continue;}
  regular++;
  const eta=a===h&&mod(a+h)===0?(labels.get(proj(x))??-1):a===h?1:-1;
  const v=[];
  const mark=(g,name)=>{if(D(g)===d-1)v.push([g,name]);};
  mark(S(x),'s');mark(T(x,1),1);mark(T(x,-1),-1);
  if(!v.length)throw Error('no right descent');
  const amt=6/v.length;
  for(const [y,name]of v){
   add(y,amt,d);
   let z;
   // Compute a genuine signed left step lifting the projected reversed edge.
   if(name==='s')z=[mod(-c),mod(-h),a,b];
   else {const sign=eta===1?name:-name;z=[mod(a+sign*c),mod(b+sign*h),c,h];}
   add(z,amt,d);
  }
 }
 const total=mass.reduce((s,v)=>s+v,0);if(total!==12*sources)throw Error('mass conservation');
 return {n,actualMatrices:gs.length,sources,regular,mixedPure,cyclicPure,lowerReserved,strictBlocks,peak,total};
}
if(require.main===module){let rows=[];for(let n=3;n<=Number(process.argv[2]??25);n+=2)rows.push(directedTwoPlaneWeights(n));console.log(JSON.stringify(rows));}
module.exports={directedTwoPlaneWeights};
