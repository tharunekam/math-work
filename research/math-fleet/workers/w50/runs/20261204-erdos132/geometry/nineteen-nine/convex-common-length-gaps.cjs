'use strict';
const {diameterCone}=require('./positive-rank-cone.cjs');
function kalmanson(n,K=9,common=true){
 const ids=Array.from({length:n},()=>[]);let k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)ids[i][j]=ids[j][i]=k++;
 const forms=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=(i+1)%n,b=(j+1)%n;if(a===j||b===i)continue;forms.push([[ids[i][j],1],[ids[a][b],1],[ids[i][b],-1],[ids[a][j],-1]]);}
 const check=common?diameterCone(forms,K):null,lo=Array.from({length:1<<K},(_,m)=>32-Math.clz32(m&-m)),hi=Array.from({length:1<<K},(_,m)=>32-Math.clz32(m));
 return dom=>{let changed=false;for(const R of forms){const t=R.map(([e,c])=>c>0?hi[dom[e]]:lo[dom[e]]);const viable=p=>Math.max(p[0],p[1])>Math.max(p[2],p[3])||Math.min(p[0],p[1])>Math.min(p[2],p[3]);
  if(!viable(t))return {ok:false,rule:'convex-length-order'};for(let j=0;j<R.length;j++){const [e]=R[j],v=dom[e];if(!(v&(v-1)))continue;const old=t[j];let mask=0;for(let q=v;q;q&=q-1){const b=q&-q;t[j]=lo[b];if(viable(t))mask|=b;}t[j]=old;if(!mask)return {ok:false,rule:'convex-length-domain'};if(mask!==v){dom[e]=mask;changed=true;}}}
 if(!changed&&check&&!check(dom))return {ok:false,rule:'common-convex-length-gaps'};return {ok:true,changed};};}
module.exports={kalmanson};