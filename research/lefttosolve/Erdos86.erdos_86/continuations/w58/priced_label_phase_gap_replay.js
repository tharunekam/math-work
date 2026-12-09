"use strict";
function replay(){
 const out={schema:1,families:[],local_assignments:0,literal_repairs:0,all_crossing_masks:0,row_optimality_checks:0,strict_fixed_mask_families:0};
 const ck=(x,msg)=>{if(!x)throw Error(msg)},pop=x=>{let c=0;for(;x;x&=x-1)c++;return c};
 let seed=17; const rnd=()=>seed=(Math.imul(1664525,seed)+1013904223)>>>0;
 const configs=[];for(let d=0;d<=3;d++)for(let b=1;b<=5;b++)configs.push([d,b]);configs.push([4,1],[4,5]);
 for(const [d,b] of configs){
  const n=d+b+2,k=d+b,i=k+1,N=1<<n,K=N/2,U=1<<d, B=1<<b, E=[],F=[],emap=new Map();
  for(let x=0;x<N;x++)for(let j=0;j<n;j++)if(!(x>>j&1)){emap.set(x*n+j,E.length);E.push([x,j])}
  const eid=(x,j)=>emap.get((x&~(1<<j))*n+j);
  for(let x=0;x<N;x++)for(let j=0;j<n;j++)for(let t=j+1;t<n;t++)if(!(x&(1<<j|1<<t)))F.push({j,t,x,es:[eid(x,j),eid(x^(1<<t),j),eid(x,t),eid(x^(1<<j),t)]});
  const L=[],base=new Uint8Array(E.length),T0=new Uint8Array(K).fill(1),isL=new Set();
  for(let v=0;v<B;v++)if(!(pop(v)%2))for(let u=0;u<U;u++){
   let x=u+(v<<d),a=eid(x,k),z=eid(x+K,k);L.push({x,a,z,u,v});isL.add(x);base[a]=base[z]=1;
   T0[x^((pop(x)%2)<<k)]=0;
  }
  for(let v=0;v<B;v++)for(let j=0;j<b;j++)if(!(v>>j&1))for(let u=0;u<U;u++){
   const bit=pop(v)%2; base[eid(K+u+(v<<d)+(bit<<k),d+j)]=1;
  }
  for(let x=0;x<K;x++)base[eid(x,i)]=T0[x];
  const hist=(g)=>{let h=0,z=0;for(const f of F){const r=f.es.reduce((s,e)=>s+g[e],0);ck(r!==4,"full square");if(!r){if(f.t===i)z++;else h++}}return {h,z}};
  const old=hist(base);ck(old.z===0,"covered mixed");
  for(let x=0;x<K;x++)for(let j=0;j<k+1;j++)if(!(x>>j&1)){let a=base[eid(x,j)],z=base[eid(x+K,j)];ck((a&&z)===(j===k&&isL.has(x)?1:0),"intersection")}
  const localEdges=[];for(let u=0;u<U;u++)for(let j=0;j<d;j++)if(!(u>>j&1))localEdges.push([u,u^(1<<j)]);
  let min=Infinity,con=Infinity,mins=0;
  for(let A=0;A<2**U;A++){
   let cut=0;for(const [x,y] of localEdges)if((A>>x&1)!==(A>>y&1))cut++;
   const h=b*pop(A)+localEdges.length-cut;
   if(h<min){min=h;mins=1}else if(h===min)mins++;
   if(cut===localEdges.length)con=Math.min(con,h);
   out.local_assignments++;
  }
  const components=B/2,fullMin=Math.min(b,d)*U/2,fullCon=d===0?0:b*U/2;
  ck(min===fullMin,"local min");ck(con===fullCon,"phase min");if(b>d)ck(mins===1,"unique min");
  const m=L.length, gap=(con-min)*components; if(gap>0)out.strict_fixed_mask_families++;
  out.families.push({d,b,n,conflicts:m,unrestricted_min:min*components,phase_min:con*components,gap,local_minimizers:mins});
  function trial(T,label){
   const g=base.slice(),D=new Map(),A=new Map();let tsize=0,del=0,ac=0;
   for(let x=0;x<K;x++){g[eid(x,i)]=T[x];tsize+=T[x]}
   for(const l of L)if(T[l.x]&&T[l.x^(1<<k)]){let a=label(l);D.set(l.x,1);A.set(l.x,a);g[a?l.a:l.z]=0;del++;ac+=a}
   let mono=0;for(const l of L)if(D.has(l.x))for(let j=0;j<d;j++)if(!(l.u>>j&1)){let y=l.x^(1<<j);if(D.has(y)&&A.get(l.x)===A.get(y))mono++}
   let z=0;for(let x=0;x<K;x++)for(let j=0;j<=k;j++)if(!(x>>j&1)&&!T[x]&&!T[x^(1<<j)]&&!base[eid(x,j)]&&!base[eid(x+K,j)])z++;
   let h=hist(g);ck(h.h===old.h+b*ac+mono&&h.z===z,"literal vacancy formula");
   ck(tsize-del<=K-m,"matching upper");ck(g.reduce((s,v)=>s+v,0)-base.reduce((s,v)=>s+v,0)===tsize-del-(K-m),"edge balance");
   if(b>d)ck(b*ac+mono>=Array.from(D.keys()).reduce((s,x)=>s+Array.from({length:d},(_,j)=>j).filter(j=>!(x>>j&1)&&D.has(x^(1<<j))).length,0),"all-layer-one optimum");
   out.literal_repairs++;out.row_optimality_checks++;return h.h-old.h;
  }
  const all=new Uint8Array(K).fill(1);
  ck(trial(all,()=>0)===localEdges.length*components,"constant");
  ck(trial(all,l=>pop(l.u)%2)===b*m/2||d===0,"parity");
  if(d>0)ck(trial(all,l=>pop(l.u)%2)===con*components,"phase exact");
  ck(trial(T0,()=>1)===0,"old row");
  for(let r=0;r<12;r++){trial(all,()=>rnd()>>>31);const T=T0.slice();for(let x=0;x<K;x++)if(!T[x])T[x]=rnd()>>>31;trial(T,()=>rnd()>>>31)}
  if(K<=8)for(let t=0;t<2**K;t++){let T=Uint8Array.from({length:K},(_,x)=>t>>x&1);trial(T,()=>0);trial(T,()=>1);out.all_crossing_masks++}
 }
 return out;
}
console.log(JSON.stringify(replay(),null,2));
