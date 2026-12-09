'use strict';
function diameterFanAngles(n,edges,K=8){
 const id=Array.from({length:n},()=>[]),adj=Array.from({length:n},()=>[]),fans=[],active=new Set();let eid=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=eid++;
 for(const [a,b] of edges){adj[a].push(b);adj[b].push(a);}
 for(let a=0;a<n;a++){
  const pts=adj[a].sort((x,y)=>(x-a+n)%n-(y-a+n)%n);
  for(let i=0;i<pts.length;i++)for(let j=i+1;j<pts.length;j++)for(let k=j+1;k<pts.length;k++){
   const e=[id[pts[i]][pts[j]],id[pts[j]][pts[k]],id[pts[i]][pts[k]]];
   fans.push(e);for(const v of e)active.add(v);
  }
 }
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b];}return Math.abs(a);};
 const cache=new Map(),maskMap=new Map();
 function inequality(i,j,k,sign){
  const key=((i*9+j)*9+k)*2+(sign>0?1:0);if(maskMap.has(key))return maskMap.get(key);
  const row=Array.from({length:K},(_,u)=>sign*((i>u)+(j>u)-(k>u)));maskMap.set(key,row);return row;
 }
 function feasible(rows){
  let A=[...new Set(rows)];const tag=A.map(row=>row.join(',')).sort().join('/');const seen=cache.get(tag);if(seen!==undefined)return seen;
  const save=ans=>{if(cache.size<200000)cache.set(tag,ans);return ans;};
  function normalize(a,strict){
   const p=a.some(x=>x>0),m=a.some(x=>x<0);
   if(!p)return (m||strict)?false:true;
   if(!m)return true;
   const g=a.reduce(gcd,0);return {a:g>1?a.map(x=>x/g):a,strict};
  }
  function dedup(r,st,d){
   const v=normalize(r,st);if(v===false)return false;if(v===true)return true;
   const k=v.a.join(',');const prior=d.get(k);if(!prior||st)d.set(k,v);return true;
  }
  let tmp=new Map();for(const a of A)if(!dedup(a,false,tmp))return save(false);
  A=[...tmp.values()];while(A.length&&A[0].a.length){
   const dim=A[0].a.length;let col=0,cost=Infinity;
   for(let j=0;j<dim;j++){let p=0,m=0;for(const {a} of A){if(a[j]>0)p++;else if(a[j]<0)m++;}const s=(p+1)*m;if(s<cost){cost=s;col=j;}}
   if(cost>1200)return save(true);
   const P=[],M=[],T=new Map();for(const v of A){const a=v.a;if(a[col]>0)P.push(v);else if(a[col]<0)M.push(v);else if(!dedup(a.filter((_,j)=>j!==col),v.strict,T))return save(false);}
   for(const u of M){if(!dedup(u.a.filter((_,j)=>j!==col),true,T))return save(false);
    for(const v of P){const e=v.a[col],f=-u.a[col],g=gcd(e,f);
     const w=u.a.map((x,j)=>x*(e/g)+v.a[j]*(f/g)).filter((_,j)=>j!==col);if(w.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>10000000))continue;
     if(!dedup(w,u.strict||v.strict,T))return save(false);
    }
   }A=[...T.values()];
  }return save(true);
 }
 const lo=x=>32-Math.clz32(x&-x),hi=x=>32-Math.clz32(x);
 function allowed(d){const rows=[];for(const [a,b,c] of fans){rows.push(inequality(hi(d[a]),hi(d[b]),lo(d[c]),1));rows.push(inequality(lo(d[a]),lo(d[b]),hi(d[c]),-1));}return feasible(rows);}
 return function propagate(d){
  if(!allowed(d))return {ok:false,rule:'diameter-fan-angle'};
  let changed=false;for(const i of active){let v=d[i];if(!(v&(v-1)))continue;let possible=0;for(let x=v;x;x&=x-1){d[i]=x&-x;if(allowed(d))possible|=d[i];}
   if(!possible)return {ok:false,rule:'diameter-fan-domain'};d[i]=possible;if(possible!==v)changed=true;}
  return {ok:true,changed};
 }
}
module.exports={diameterFanAngles};
