"use strict";
function replay(){
 const ck=(v,m)=>{if(!v)throw Error(m)};
 function cube(n){
  const N=1<<n,K=N/2,edges=[],idx=Array.from({length:n},()=>Array(N)),rows=Array(n).fill(0),faces=[];
  for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x>>i&1)){let e=edges.length;edges.push([i,x]);idx[i][x]=idx[i][x^(1<<i)]=e;rows[i]|=1<<e}
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x>>i&1)&&!(x>>j&1))faces.push({i,j,mask:[idx[i][x],idx[i][x^(1<<j)],idx[j][x],idx[j][x^(1<<i)]].reduce((a,e)=>a|(1<<e),0)});
  const pop=x=>{x>>>=0;let z=0;while(x){x=(x&(x-1))>>>0;z++}return z};
  const valid=h=>faces.every(f=>(h&f.mask)!==f.mask);
  function stat(h){let e=pop(h),z=0,zj=Array(n).fill(0),ej=rows.map(x=>pop(x&h)),pairs=Array.from({length:n},()=>Array(n).fill(0));for(const f of faces)if(!(h&f.mask)){z++;zj[f.i]++;zj[f.j]++;pairs[f.i][f.j]++;pairs[f.j][f.i]++}return {e,z,zj,ej,pairs}}
  function repair(h,i,T,all){let g=h&~rows[i],sites=edges.filter(e=>e[0]===i).map(e=>e[1]),at=new Map(sites.map((x,k)=>[x,k])),ds=[];for(let k=0;k<K;k++)if(T>>k&1)g|=1<<idx[i][sites[k]];
   for(let j=0;j<n;j++)if(j!==i)for(const x of sites)if(!(x>>j&1)&&(T>>at.get(x)&1)&&(T>>at.get(x^(1<<j))&1)){let a=idx[j][x],b=idx[j][x^(1<<i)];if((g>>a&1)&&(g>>b&1))ds.push([a,b])}
   let out=[];for(let l=0;l<(all?(1<<ds.length):1);l++){let q=g;for(let k=0;k<ds.length;k++)q&=~(1<<ds[k][all?(l>>k&1):((T+k+i)&1)]);out.push(q)}return out}
  function perm(xs){return xs.length?xs.flatMap((x,i)=>perm(xs.filter((_,j)=>j!==i)).map(a=>[x,...a])):[[]]}
  return {n,N,K,edges,idx,rows,faces,pop,valid,stat,repair,orders:perm(Array.from({length:n},(_,i)=>i))}
 }
 const C=[null,null,cube(2),cube(3),cube(4)],gs={};for(let n=2;n<=3;n++){gs[n]=[];for(let h=0;h<1<<C[n].edges.length;h++)if(C[n].valid(h))gs[n].push(h)}
 ck(gs[2].length===15&&gs[3].length===2902,"census");
 const q4=C[4],top=gs[3].filter(x=>C[3].pop(x)===9),sample=new Set();for(const a of top)for(const b of top){let h=0;for(let e=0;e<12;e++){let [i,x]=C[3].edges[e];if(a>>e&1)h|=1<<q4.idx[i][x];if(b>>e&1)h|=1<<q4.idx[i][x+8]}for(let t=0;t<256;t++)if(q4.pop(t)===6){let g=h;for(let x=0;x<8;x++)if(t>>x&1)g|=1<<q4.idx[3][x];if(q4.valid(g))sample.add(g)}}
 ck(sample.size===8,"Q4 maxima");let max4=[...sample],seed=2901;const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>8};
 for(let k=0;k<32;k++){let h=0,es=Array.from({length:32},(_,i)=>i);for(let i=31;i>0;i--){let j=rng()%(i+1);[es[i],es[j]]=[es[j],es[i]]}for(const e of es)if(q4.valid(h|1<<e))h|=1<<e;if(k%2===0)for(let j=0;j<3;j++)h&=~(1<<(rng()%32));sample.add(h)}gs[4]=[...sample];
 const prices=[[0,1],[1,8],[1,4],[1,1],[3,1]],raw=(s,n,a,b)=>b*(n-1)*s.e-4*a*s.z,max={};for(let n=2;n<=4;n++)max[n]=prices.map(([a,b])=>n===4?24*3*b:Math.max(...gs[n].map(h=>raw(C[n].stat(h),n,a,b))));
 const out={schema:1,graphs:{2:gs[2].length,3:gs[3].length,4:gs[4].length},q4_exact_maxima:8,prices,trajectories:0,neutral_trajectories:0,global_neutral_trajectories:0,boundaries:0,axis_checks:0,positive_tail:0,positive_neutral_tail:0,positive_global_neutral_tail:0,lag_checks:0,partitions:0,block_only_checks:0,positive_crossblock:0,vacancy_checks:0,neutral_candidates:0};
 function audit(c,order,states,pi,neutral){
  const {n}=c,[a,b]=prices[pi],M=max[n-1][pi],ss=states.map(c.stat),last=ss[n],pos=Array(n);order.forEach((j,t)=>pos[j]=t);
  const events=[];for(let t=0;t<n;t++){ck(c.valid(states[t])&&c.valid(states[t+1]),"valid");for(let j=0;j<n;j++)if(j!==order[t]){ck(!(states[t+1]&c.rows[j]&~states[t]),"addition outside row");let mask=states[t]&~states[t+1]&c.rows[j];if(mask)events.push({j,t,mask,count:c.pop(mask)})}}
  let lags=0,sumTail=0,global=neutral&&raw(ss[0],n,a,b)===max[n][pi];if(global)out.global_neutral_trajectories++;
  for(const e of events)if(pos[e.j]<e.t)lags+=(e.t-pos[e.j])*e.count;
  for(let t=0;t<=n;t++){
   let s=ss[t],de=last.e-s.e,dz=last.z-s.z,gamma=raw(last,n,a,b)-raw(s,n,a,b),D=0,defsum=0,cross=0;
   for(let j=0;j<n;j++)if(pos[j]<t){let d=s.ej[j]-last.ej[j],dj=last.zj[j]-s.zj[j],charge=0;for(let k=0;k<n;k++)if(pos[k]>=t)charge+=s.pairs[j][k];ck(d>=0&&dj>=-charge,"tail vacancy persistence");let def=2*M-b*(n-2)*(s.e-s.ej[j])+4*a*(s.z-s.zj[j]);let gain=b*(n-2)*(de+d)-4*a*(dz-dj);ck(gain===gamma+b*(n-2)*d-b*de+4*a*dj,"facet gain");ck(def>=0&&gain<=def,"facet cap");ck(b*(n-2)*d<=def-gamma+b*de+4*a*charge,"axis bound");D+=d;defsum+=def;cross+=charge;out.axis_checks++}
   const physical=events.filter(e=>pos[e.j]<t&&e.t>=t).reduce((z,e)=>z+e.count,0);
   ck(D===physical,"tail event identity");ck(b*(n-2)*D<=defsum+t*(b*de-gamma)+4*a*cross,"boundary inequality");let totalDef=2*n*M-(n-2)*raw(s,n,a,b);ck(defsum<=totalDef,"total deficit");
   if(neutral)ck(gamma===0,"neutral");if(global&&a===0)ck(b*(n-2)*D<=totalDef,"global bound");
   out.boundaries++;if(D){out.positive_tail++;if(neutral)out.positive_neutral_tail++;if(global)out.positive_global_neutral_tail++}sumTail+=D;
  }
  ck(sumTail===lags,"lag identity");out.lag_checks++;
  const pre=events.filter(e=>pos[e.j]>e.t).reduce((z,e)=>z+e.count,0);
  for(let cuts=0;cuts<1<<(n-1);cuts++){
   let block=[0];for(let t=1;t<n;t++)block[t]=block[t-1]+(cuts>>(t-1)&1);
   let bad=0,mass=0,post=0,charge=0;for(let t=1;t<n;t++)if(cuts>>(t-1)&1)charge+=events.filter(e=>pos[e.j]<t&&e.t>=t).reduce((z,e)=>z+e.count,0);
   for(const e of events)if(block[pos[e.j]]!==block[e.t]){bad|=e.mask;mass+=e.count;if(pos[e.j]<e.t)post+=e.count}
   ck(post<=charge&&mass<=pre+charge&&c.pop(bad)<=mass,"block boundary charge");if(mass)out.positive_crossblock++;
   for(let t=0;t<n;t++){const A=states[t]&~bad,B=states[t+1]&~bad;ck(c.valid(A)&&c.valid(B),"pruned valid");for(let j=0;j<n;j++)if(block[pos[j]]!==block[t])ck(((A^B)&c.rows[j])===0,"block-only");let u=c.stat(A);ck(ss[t].e-u.e<=c.pop(bad)&&u.z-ss[t].z<=(n-1)*c.pop(bad),"pruned vacancy budget");out.block_only_checks++;out.vacancy_checks++}
   const v=c.stat(states[n]&~bad);ck(v.z-last.z<=(n-1)*c.pop(bad),"final vacancy");out.partitions++;
  }
  out.trajectories++;if(neutral)out.neutral_trajectories++;
 }
 for(let n=3;n<=4;n++){let c=C[n];for(const h of gs[n])for(const order of c.orders){let g=h,states=[h];for(const i of order){g=c.repair(g,i,rng()%(1<<c.K),false)[0];states.push(g)}for(let pi=0;pi<prices.length;pi++)audit(c,order,states,pi,false);
  for(let pi=0;pi<prices.length;pi++){let [a,b]=prices[pi],r=raw(c.stat(h),n,a,b);g=h;states=[g];let seen=new Set();for(const i of order){let best=g,bd=-1;let old=c.edges.filter(e=>e[0]===i).reduce((z,e,k)=>z|((g>>c.idx[i][e[1]]&1)<<k),0);let masks=n===3||max4.includes(h)?Array.from({length:1<<c.K},(_,t)=>t):[old,85,170];for(const T of masks)for(const cand of c.repair(g,i,T,n===3)){out.neutral_candidates++;if(raw(c.stat(cand),n,a,b)!==r)continue;let d=0;for(const j of seen)d+=c.pop(g&c.rows[j]&~cand);if(d>bd){best=cand;bd=d}}g=best;states.push(g);seen.add(i)}audit(c,order,states,pi,true)}
 }}
 return out
}
console.log(JSON.stringify(replay()));
