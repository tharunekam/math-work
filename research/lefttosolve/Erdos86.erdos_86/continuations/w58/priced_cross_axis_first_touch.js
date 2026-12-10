"use strict";
const result = (function replay(){
 const check=(x,m)=>{if(!x)throw Error(m)};
 function cube(n){
  const N=1<<n,K=N>>1,edges=[],idx=Array.from({length:n},()=>Array(N).fill(-1)),rows=Array(n).fill(0),faces=[];
  for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x>>i&1)){let e=edges.length;edges.push([i,x]);idx[i][x]=idx[i][x^(1<<i)]=e;rows[i]|=1<<e}
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x>>i&1)&&!(x>>j&1)){let es=[idx[i][x],idx[i][x^(1<<j)],idx[j][x],idx[j][x^(1<<i)]];faces.push({i,j,mask:es.reduce((a,e)=>a|(1<<e),0)})}
  const pop=x=>{x>>>=0;let c=0;while(x){x=(x&(x-1))>>>0;c++}return c};
  const valid=h=>faces.every(f=>(h&f.mask)!==f.mask);
  const stat=h=>{let e=pop(h),z=0,zj=Array(n).fill(0),pairs=Array.from({length:n},()=>Array(n).fill(0));for(const f of faces)if(!(h&f.mask)){z++;zj[f.i]++;zj[f.j]++;pairs[f.i][f.j]++;pairs[f.j][f.i]++}return {e,z,zj,pairs,ej:rows.map(r=>pop(r&h))}};
  function repairs(h,i,T,all=false){
   const sites=edges.filter(e=>e[0]===i).map(e=>e[1]),at=new Map(sites.map((x,k)=>[x,k])),ds=[];let base=h&~rows[i];
   for(let k=0;k<K;k++)if(T>>k&1)base|=1<<idx[i][sites[k]];
   for(let j=0;j<n;j++)if(j!==i)for(const x of sites)if(!(x>>j&1)){let y=x^(1<<j);if((T>>at.get(x)&1)&&(T>>at.get(y)&1)){let a=idx[j][x],b=idx[j][x^(1<<i)];if((base>>a&1)&&(base>>b&1))ds.push([a,b])}}
   if(!all){let g=base;for(let k=0;k<ds.length;k++)g&=~(1<<ds[k][(T+k+i)&1]);return [g]}
   let result=[];for(let l=0;l<(1<<ds.length);l++){let g=base;for(let k=0;k<ds.length;k++)g&=~(1<<ds[k][l>>k&1]);result.push(g)}return result;
  }
  function orders(xs){if(!xs.length)return [[]];return xs.flatMap((x,i)=>orders(xs.filter((_,j)=>i!==j)).map(p=>[x,...p]))}
  return {n,N,K,edges,idx,rows,faces,pop,valid,stat,repairs,orders:orders(Array.from({length:n},(_,i)=>i))};
 }
 const C=[null,null,cube(2),cube(3),cube(4)],census={};
 for(let n=2;n<=3;n++){const c=C[n];census[n]=[];for(let h=0;h<(1<<c.edges.length);h++)if(c.valid(h))census[n].push(h)}
 check(census[2].length===15&&census[3].length===2902,"census");
 const prices=[[0,1],[1,8],[1,4],[1,1],[3,1]],maxima={};
 const raw=(s,n,a,b)=>b*(n-1)*s.e-4*a*s.z;
 for(let n=2;n<=3;n++)maxima[n]=prices.map(([a,b])=>Math.max(...census[n].map(h=>raw(C[n].stat(h),n,a,b))));
 let seed=1729;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>8};
 const c4=C[4],q4set=new Set(),top=census[3].filter(h=>C[3].pop(h)===9);
 for(const a of top)for(const b of top){
  let h=0;for(let e=0;e<C[3].edges.length;e++){let [i,x]=C[3].edges[e];if(a>>e&1)h|=1<<c4.idx[i][x];if(b>>e&1)h|=1<<c4.idx[i][x+8]}
  for(let t=0;t<256;t++)if(c4.pop(t)===6){let g=h;for(let x=0;x<8;x++)if(t>>x&1)g|=1<<c4.idx[3][x];if(c4.valid(g))q4set.add(g)}
 }
 check(q4set.size===8,"Q4 maxima");const q4max=[...q4set];
 for(let k=0;k<96;k++){let h=0,es=Array.from({length:32},(_,i)=>i);for(let i=31;i>0;i--){let j=rand()%(i+1);[es[i],es[j]]=[es[j],es[i]]}for(const e of es){let g=h|(1<<e);if(c4.valid(g))h=g}if(k%2===0)for(let j=0;j<3;j++)h&=~(1<<(rand()%32));q4set.add(h)}
 maxima[4]=prices.map(([a,b])=>Math.max(...q4max.map(h=>raw(c4.stat(h),4,a,b))));
 check(prices.every(([a,b],i)=>maxima[4][i]===24*3*b),"covered Q4 optimum");
 const counts={schema:1,graphs:{2:census[2].length,3:census[3].length,4:q4set.size},q4_exact_maxima:q4max.length,prices,random_trajectories:0,neutral_trajectories:0,prefix_checks:0,aggregate_checks:0,facet_identity_checks:0,physical_deletion_checks:0,positive_predeletions:0,positive_vacancy_charges:0,neutral_positive_predeletions:0,global_neutral_trajectories:0,global_neutral_predeletions:0,zero_price_global_checks:0,neutral_candidates:0};
 function audit(c,h,order,states,pi,neutral){
  const {n}=c,[a,b]=prices[pi],s0=c.stat(h),r0=raw(s0,n,a,b),M=maxima[n-1][pi];let totalD=0,totalDef=0,totalE=0,totalG=0,totalZ=0,physical=0;const seen=new Set();
  for(let t=0;t<n;t++){
   let j=order[t],g=states[t],s=c.stat(g);check(c.valid(g),"valid prefix");
   check((g&c.rows[j]&~h)===0,"untouched additions");
   let d=s0.ej[j]-s.ej[j],de=s.e-s0.e,dz=s.z-s0.z,dzj=s.zj[j]-s0.zj[j],gamma=raw(s,n,a,b)-r0,zcap=0;
   for(const k of seen)zcap+=s0.pairs[j][k];
   for(let k=0;k<n;k++)if(k!==j&&!seen.has(k))check(s.pairs[j][k]>=s0.pairs[j][k],"vacancy persists");
   check(d>=0&&dzj>=-zcap,"predeletion and vacancy charge");
   let def=2*M-(b*(n-2)*(s0.e-s0.ej[j])-4*a*(s0.z-s0.zj[j]));
   let gain=b*(n-2)*(de+d)-4*a*(dz-dzj);
   check(gain===gamma+b*(n-2)*d-b*de+4*a*dzj,"exact restricted gain");
   check(def>=0&&gain<=def,"facet cap");
   check(b*(n-2)*d<=def-gamma+b*de+4*a*zcap,"prefix inequality");
   if(neutral)check(gamma===0,"neutral prefix");
   totalD+=d;totalDef+=def;totalE+=de;totalG+=gamma;totalZ+=zcap;counts.prefix_checks++;
   if(d)counts.positive_predeletions++;if(zcap)counts.positive_vacancy_charges++;if(neutral&&d)counts.neutral_positive_predeletions++;
   const next=states[t+1];for(let k=0;k<n;k++)if(k!==j&&!seen.has(k)){check((next&c.rows[k]&~g)===0,"literal monotonicity");physical+=c.pop(g&c.rows[k]&~next)}
   seen.add(j);
  }
  check(totalD===physical,"actual before-first-axis deletion count");counts.physical_deletion_checks++;
  check(totalDef===2*n*M-(n-2)*r0,"sum normalized facet deficit");counts.facet_identity_checks++;
  check(totalZ===s0.z,"each initial vacancy charged once");
  check(b*(n-2)*totalD<=totalDef-totalG+b*totalE+4*a*s0.z,"aggregate budget");counts.aggregate_checks++;
  if(neutral&&r0===maxima[n][pi]){counts.global_neutral_trajectories++;counts.global_neutral_predeletions+=totalD;if(a===0){check(b*(n-2)*totalD<=totalDef,"zero price global");counts.zero_price_global_checks++}}
 }
 for(let n=3;n<=4;n++){
  const c=C[n],gs=n===3?census[3]:[...q4set];
  for(const h of gs)for(const order of c.orders){
   let g=h,states=[h];for(const i of order){const T=rand()%(1<<c.K);g=c.repairs(g,i,T)[0];check(c.valid(g),"random repair");states.push(g)}
   for(let pi=0;pi<prices.length;pi++){audit(c,h,order,states,pi,false);counts.random_trajectories++}
   // For neutral paths: all masks and labels on Q3, one deterministic label
   // per mask on Q4 maxima; sampled masks on the other Q4 inputs.
   for(let pi=0;pi<prices.length;pi++){
    const [a,b]=prices[pi],r=raw(c.stat(h),n,a,b);let g=h,states=[g],seen=new Set();
    for(const i of order){
     let best=g,bd=-1;const old=c.edges.filter(e=>e[0]===i).reduce((z,e,k)=>z|((g>>c.idx[i][e[1]]&1)<<k),0);
     let masks=n===3||q4max.includes(h)?Array.from({length:1<<c.K},(_,t)=>t):[old,85,170];
     for(const T of masks)for(const cand of c.repairs(g,i,T,n===3)){
      counts.neutral_candidates++;if(raw(c.stat(cand),n,a,b)!==r)continue;
      check(c.valid(cand),"neutral valid");let d=0;for(let k=0;k<n;k++)if(k!==i&&!seen.has(k))d+=c.pop(g&c.rows[k]&~cand);
      if(d>bd){best=cand;bd=d}
     }
     g=best;states.push(g);seen.add(i)
    }
    audit(c,h,order,states,pi,true);counts.neutral_trajectories++;
   }
  }
 }
 return counts;
})();
console.log(JSON.stringify(result));
