"use strict";
function replay(){
 const check=(x,m)=>{if(!x)throw Error(m)};
 const parity=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
 const out={schema:1,base_graphs:{},lifts:0,base_faces:0,lift_faces:0,guard_site_checks:0,guard_neighbour_checks:0,data_edge_checks:0,missing_data_edges:0,normal_blocker_danger_checks:0,special_blocker_checks:0,disjoint_blocker_triples:0,protected_empty_faces:0,edge_formula_checks:0,vacancy_bound_checks:0,configurations:{}};
 let seed=0x514e3bc7;const rng=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
 function scan(n,a,fn){
  let N=1<<n,e=0,z=0,full=0;
  for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i))){check(a[i*N+x]===a[i*N+(x^(1<<i))],"endpoint symmetry");e+=a[i*N+x]}
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j)))){
   let es=[i*N+x,i*N+(x^(1<<j)),j*N+x,j*N+(x^(1<<i))],v=es.map(t=>a[t]),s=v[0]+v[1]+v[2]+v[3];
   if(!s)z++;if(s===4)full++;if(fn)fn(i,j,x,es,v,s);
  }return {e,z,full,F:n*(n-1)*2**(n-3),E:n*N/2}
 }
 function baseGraphs(m){
  let M=1<<m,es=[];for(let i=0;i<m;i++)for(let x=0;x<M;x++)if(!(x&(1<<i)))es.push([i,x]);
  const mk=mask=>{let a=new Uint8Array(m*M);for(let t=0;t<es.length;t++)if(mask&(1<<t)){let [i,x]=es[t];a[i*M+x]=a[i*M+(x^(1<<i))]=1}return a};
  let gs=[];
  if(m<=3){for(let g=0;g<2**es.length;g++){let a=mk(g);if(!scan(m,a).full)gs.push(a)}}
  else for(let q=0;q<24;q++){let a=mk(0),ord=es.slice();for(let j=ord.length-1;j>0;j--){let k=rng()%(j+1);[ord[j],ord[k]]=[ord[k],ord[j]]}for(let [i,x] of ord){if(rng()%5===0)continue;a[i*M+x]=a[i*M+(x^(1<<i))]=1;if(scan(m,a).full)a[i*M+x]=a[i*M+(x^(1<<i))]=0}gs.push(a)}
  return gs;
 }
 function lift(m,G,l,r){
  const M=1<<m,S=1<<l,k=2*r*(S-1),K=1<<k,n=m+k,N=M*K;
  const cols=[];for(let c=1;c<S;c++)for(let h=0;h<r;h++)cols.push(c);
  const types=new Uint8Array(K),sigma=new Uint8Array(K),mask=new Uint32Array(K);
  for(let y=0;y<K;y++){
   let s=0,p=parity(y),gm=0;
   for(let t=0;t<cols.length;t++){let pp=parity((y>>>(2*t))&3);if(pp)s^=cols[t];gm|=1<<(2*t+(p^pp))}
   sigma[y]=s;types[y]=s<2?s:2;mask[y]=gm;
  }
  for(let y=0;y<K;y++){
   let counts=new Uint16Array(S);
   for(let a=0;a<k;a++)if(mask[y]&(1<<a)){
    let yy=y^(1<<a);check(mask[yy]&(1<<a),"guard symmetry");counts[sigma[yy]]++;out.guard_neighbour_checks++;
   }
   for(let s=0;s<S;s++)check(counts[s]===(s===sigma[y]?0:r),"syndrome neighbour multiplicity");
   out.guard_site_checks++;
  }
  let A=new Uint8Array(n*N);
  for(let y=0;y<K;y++)for(let x=0;x<M;x++){
   const v=y*M+x,t=types[y];
   for(let i=0;i<m;i++)A[i*N+v]=t===2?G[i*M+x]:(!G[i*M+x]&&parity(x&~(1<<i))===t?1:0);
   for(let a=0;a<k;a++)A[(m+a)*N+v]=((mask[y]&(1<<a))&&types[y]!==types[y^(1<<a)])?1:0;
  }
  const bs=scan(m,G);out.base_faces+=bs.F;
  let protectedZ=0;
  const ls=scan(n,A,(i,j,v,es,b,s)=>{if(!s&&j<m&&types[v>>>m]===2)protectedZ++});
  check(!ls.full,"lift square-free");out.lift_faces+=ls.F;out.protected_empty_faces+=protectedZ;
  check(protectedZ===(S-2)*K/S*bs.z,"exact protected vacancies");
  let dataE=(S-2)*K/S*bs.e+K/S*(bs.E-bs.e),guardE=M*r*K/S*(2*(S-2)+1);
  check(ls.e===dataE+guardE,"exact lifted cardinality");out.edge_formula_checks++;
  // |v'-v| <= 1 - fraction of normal data-data faces.
  let normalF=(S-2)*K/S*bs.F;
  check(Math.abs(ls.z*bs.F-bs.z*ls.F)<=(ls.F-normalF)*bs.F,"vacancy error");
  out.vacancy_bound_checks++;
  for(let i=0;i<m;i++)for(let y=0;y<K;y++)for(let x=0;x<M;x++)if(!(x&(1<<i))){
   let v=y*M+x,t=types[y],e=A[i*N+v],old=G[i*M+x],row=parity(x&~(1<<i));
   out.data_edge_checks++;
   if(e)continue;
   out.missing_data_edges++;
   let b=0,d=0,b0=0,d0=0,seen=new Set();
   for(let j=0;j<m;j++)if(j!==i){
    let u=x^(1<<j),lo=x&~(1<<j);
    if(G[j*M+lo]&&G[j*M+(lo^(1<<i))]){if(G[i*M+u])b0++;else d0++}
    if(A[j*N+v]&&A[j*N+(v^(1<<i))]){if(A[i*N+(v^(1<<j))])b++;else d++}
   }
   if(t===2)check(b===b0&&d===d0,"normal data blockers unchanged");
   let bm=0,dm=0;
   for(let j=m;j<n;j++)if(A[j*N+v]&&A[j*N+(v^(1<<i))]){
    const u=v^(1<<j);
    if(A[i*N+u]){
     bm++;
     const ids=[i*N+u,j*N+(v&~(1<<j)),j*N+((v^(1<<i))&~(1<<j))];
     for(let id of ids){check(!seen.has(id)&&id!==i*N+v,"blocker edge-disjointness");seen.add(id)}
     out.disjoint_blocker_triples++;
    }else dm++;
   }
   check(bm>=r,"every missing data edge protected");
   if(t===2){check(bm===r&&dm===r&&b+bm===b0+r&&d+dm===d0+r,"exact normal increments");out.normal_blocker_danger_checks++}
   else{check(bm===(old?r*(S-2):r),"special exact blockers");check(bm+dm===r*(S-1)-r*0,"special incident guards");out.special_blocker_checks++}
  }
  const key=m+","+l+","+r;
  out.configurations[key]=(out.configurations[key]||0)+1;out.lifts++;
 }
 for(let m=2;m<=4;m++){
  const gs=baseGraphs(m);out.base_graphs[m]=gs.length;
  for(const G of gs)lift(m,G,2,1);
  if(m===2){lift(m,gs[0],2,2);lift(m,gs[gs.length-1],2,2);lift(m,gs[0],3,1)}
 }
 return out;
}
console.log(JSON.stringify(replay()));
