'use strict';
const {impossible}=require('./positive-rank-cone.cjs');
/* The shorter arc between directions of two incident diameters has size
   2 asin(chord/(2D)). The same angle scale applies at all centers. */
function wedgeOrders(n,edges,K=9,probe=true){
 const id=Array.from({length:n},()=>[]);let ei=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=ei++;
 const ori=(a,b,c)=>c===a||c===b?0:((c-a+n)%n>(b-a+n)%n?1:-1),cross=(u,v)=>ori(...u,v[1])||-ori(...u,v[0]),u=edges[0],axes=[u,...edges.slice(1).map(v=>cross(u,v)>0?v:[v[1],v[0]]).sort((a,b)=>-cross(a,b))],N=axes.length;
 const list=[],idx=[];for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){const a=axes[i],b=axes[j],p=a.find(x=>b.includes(x));if(p===undefined)continue;const same=a.indexOf(p)===b.indexOf(p),e=id[a[1-a.indexOf(p)]][b[1-b.indexOf(p)]],arc=Array.from({length:N},(_,t)=>+(same===(i<=t&&t<j)));let h=idx.indexOf(e);if(h<0){h=idx.length;idx.push(e);}list.push({h,arc});}
 const cache=new Map(),lo=v=>32-Math.clz32(v&-v),hi=v=>32-Math.clz32(v);function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){const r=a%b;a=b;b=r;}return a;}
 function test(ds){const key=ds.join(',');if(cache.has(key))return cache.get(key);const eq=[],st=[];for(let i=0;i<N;i++)st.push(Array.from({length:N},(_,j)=>+(i===j)));for(const W of list){const r=ds[W.h],s=W.arc.map(x=>1-3*x);(r===1<<(K-1)?eq:st).push(s);}
 for(let i=1;i<list.length;i++)for(let j=0;j<i;j++){const a=list[i],b=list[j],x=ds[a.h],y=ds[b.h],f=a.arc.map((v,k)=>v-b.arc[k]);if(a.h===b.h||(x===y&&!(x&(x-1))))eq.push(f);else if(lo(x)>hi(y))st.push(f);else if(hi(x)<lo(y))st.push(f.map(z=>-z));}
 let m=0;const piv=[];for(let j=0;j<N;j++){const q=eq.findIndex((r,i)=>i>=m&&r[j]);if(q<0)continue;[eq[q],eq[m]]=[eq[m],eq[q]];const p=eq[m],a=p[j];function change(r){const b=r[j];if(!b)return r;const v=r.map((x,l)=>Math.sign(a)*(a*x-b*p[l]));if(v.some(x=>Math.abs(x)>2**23))throw Error('angle row growth');const g=v.reduce(gcd,0);return g>1?v.map(x=>x/g):v;}for(let i=0;i<eq.length;i++)if(i!==m)eq[i]=change(eq[i]);for(let i=0;i<st.length;i++)st[i]=change(st[i]);piv.push(j);m++;}
 const free=Array.from({length:N},(_,i)=>i).filter(i=>!piv.includes(i)),ok=free.length>0&&!impossible(st.map(r=>free.map(i=>r[i])),free.length,90);if(cache.size<60000)cache.set(key,ok);return ok;}
 return d=>{const v=idx.map(e=>d[e]);if(!test(v))return {ok:false,rule:'diameter-wedge-angle'};let changed=false;if(probe)for(let j=0;j<v.length;j++){const f=v[j];if(!(f&(f-1)))continue;let mask=0;for(let q=f;q;q&=q-1){const b=q&-q;v[j]=b;if(test(v))mask|=b;}if(!mask)return {ok:false,rule:'diameter-wedge-support'};if(mask!==f){d[idx[j]]=mask;changed=true;}v[j]=mask;}return {ok:true,changed};};
}
module.exports={wedgeOrders};