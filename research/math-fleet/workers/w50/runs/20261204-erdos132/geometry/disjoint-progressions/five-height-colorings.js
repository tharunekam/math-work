/* Coloring witnesses for all modular terminal subpalettes. */
'use strict';
const {make,grade}=require('./five-height-residue.js');
function certify(v){
 const p=v.p,t=v.t,mod=x=>(x%p+p)%p;
 const sub=(a,b)=>mod(a%p-b%p)+p*mod(Math.floor(a/p)-Math.floor(b/p));
 const sq=e=>{const x=e%p,y=Math.floor(e/p);return [mod(x*x-y*y),mod(2*x*y)];};
 const add=(a,b)=>{const [j,k]=sq(sub(a[0],b[0])),[l,m]=sq(sub(a[1],b[1]));return mod(j+t*l)+p*mod(k+t*m);};
 const known=new Set([...v.old,...v.u]),ds=v.pts.map(a=>v.pts.map(b=>add(a,b))),left=new Set();
 for(let i=0;i<ds.length;i++)for(let j=0;j<i;j++)if(!known.has(ds[i][j]))left.add(ds[i][j]);
 const extra=[...left],need=Math.min(3-v.u.length,extra.length),cases=[];
 function go(choice,i){
  if(choice.length<need){for(let j=i;j<extra.length;j++)go([...choice,extra[j]],j+1);return;}
  const palette=new Set([...known,...choice]),N=ds.length,col=Array(N).fill(-1);
  function color(){
   let best=-1,sat=-1,degree=-1,forb=null;
   for(let a=0;a<N;a++)if(col[a]<0){const used=new Set();let d=0;for(let b=0;b<N;b++)if(a!==b&&palette.has(ds[a][b])){d++;if(col[b]>=0)used.add(col[b]);}
    if(used.size>sat||used.size===sat&&d>degree){best=a;sat=used.size;degree=d;forb=used;}}
   if(best<0)return true;const last=Math.min(v.limit-2,Math.max(-1,...col)+1);
   for(let k=0;k<=last;k++)if(!forb.has(k)){col[best]=k;if(color())return true;col[best]=-1;}return false;
  }
  if(!color())throw Error('need a non-coloring clique certificate');
  cases.push({extra:choice,col});
 }
 go([],0);return {p,t,limit:v.limit,known:[...known],fresh:v.u.length,pts:v.pts,remaining:extra,cases};
}
function loadAll(){
 const prev=require('./five-height-irrational-receipt.json'),out=[];
 for(const h of [0,1]){const base=make(h);for(const x of prev.filter(z=>z.h===h&&z.mutual)){
  const r=grade(base,x.f,3,true,true);for(const c of r.cases)out.push(certify({...c,p:r.p,t:r.t,limit:r.limit,old:r.old}));
 }}return out;
}
module.exports={certify,loadAll};if(require.main===module)console.log(JSON.stringify(loadAll()));
