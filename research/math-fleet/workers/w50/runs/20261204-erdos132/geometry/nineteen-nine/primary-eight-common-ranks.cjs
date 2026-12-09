'use strict';
function make(n,D,L){
 const idx=Array.from({length:n},()=>[]),initial=[];let e=0;const key=(a,b)=>1<<a|1<<b,ds=new Set(D.map(([a,b])=>key(a,b))),ls=new Set(L.map(([a,b])=>key(a,b)));
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){idx[a][b]=idx[b][a]=e++;initial.push(ds.has(key(a,b))?256:ls.has(key(a,b))?128:127);}
 const terms=new Map();function inequalities(order,set){const tag=(set===ds?'D':'L')+order.join(',');if(terms.has(tag))return terms.get(tag);const rows=[];
  for(let i=0;i<order.length;i++){const a=order[i];let prev=-1,passed=false;for(let k=1;k<order.length;k++){
   const b=order[(i+k)%order.length],e=idx[a][b];if(set.has(key(a,b))){passed=true;prev=-1;continue;}
   if(prev>=0)rows.push(passed?[e,prev]:[prev,e]);prev=e;
  }}terms.set(tag,rows);return rows;}
 const root=inequalities(Array.from({length:8},(_,j)=>j),ds),pc=Array.from({length:512},(_,v)=>{let n=0;for(;v;v&=v-1)n++;return n;});
 function clique(adj,mask,k){if(!k)return true;while(mask){if(pc[mask&511]+pc[mask>>9&511]+pc[mask>>18]<k)return false;const b=mask&-mask,j=31-Math.clz32(b);mask^=b;if(clique(adj,mask&adj[j],k-1))return true;}return false;}
 function propagate(orders,subsets=true,seed=null){const dom=seed?initial.map((x,j)=>x&seed[j]):initial.slice(),rows=[...root];for(const o of orders)rows.push(...inequalities(o,ls));
  for(;;){let change=false;for(const [a,b]of rows){const x=dom[a],y=dom[b],u=x&((1<<(31-Math.clz32(y)))-1),v=y&~(2*(x&-x)-1);
   if(!u||!v)return {ok:false,rule:'shared-radial-chain'};if(u!==x||v!==y){dom[a]=u;dom[b]=v;change=true;}}
   const sub=Array(128).fill(0);let total=0;for(const d of dom)if(d<128){sub[d]++;total++;}for(let k=1;k<128;k*=2)for(let m=0;m<128;m++)if(m&k)sub[m]+=sub[m^k];
   for(let m=1;m<128;m++){const available=total-sub[127^m],quota=20*pc[m];if(available<quota)return {ok:false,rule:'rare-frequency'};if(available===quota){for(let j=0;j<dom.length;j++){const y=dom[j]&m;if(y&&y!==dom[j]){dom[j]=y;change=true;}}}}
   if(!change)break;
  }
  if(subsets)for(let m=0;m<512;m++){const size=pc[m],k=size===6?8:size===7?11:size===8?16:0;if(!k)continue;
   const adj=Array(n).fill(0);for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(!(dom[idx[a][b]]&~m)){adj[a]|=1<<b;adj[b]|=1<<a;}
   if(clique(adj,(1<<n)-1,k))return {ok:false,rule:'induced-palette-'+k};
  }return {ok:true,dom};
 }
 return {propagate};
}
module.exports={make};
