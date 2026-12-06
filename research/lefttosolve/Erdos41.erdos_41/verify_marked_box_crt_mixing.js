// Exact finite checks for MarkedBoxCRTMixing.md. No floating-point Fourier evaluation.
'use strict';
let seed=41901;
function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function assert(b){if(!b)throw Error('check failed')}
function b3(a){let s=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){let t=a[i]+a[j]+a[k];if(s.has(t))return false;s.add(t)}return true}
function energy(rows,d,q){let cnt=new Map(),base=new Map();for(let r of rows){let z=r.x%(d*q), t=z%d;cnt.set(z,(cnt.get(z)||0n)+r.w);base.set(t,(base.get(t)||0n)+r.w)}let a=0n,b=0n,abs=0n;for(let v of cnt.values())a+=v*v;for(let v of base.values())b+=v*v;for(let z=0;z<d*q;z++){let v=BigInt(q)*(cnt.get(z)||0n)-(base.get(z%d)||0n);abs+=v<0n?-v:v}return {e:BigInt(d*q)*a-BigInt(d)*b,abs}}
function* levels(k,L,a=[]){if(a.length===k){yield a;return}for(let i=0;i<=L;i++)yield* levels(k,L,[...a,i])}
function key(r,ls){return r.mark.map((a,i)=>Math.floor(a/2**ls[i])).join(',')}
function boxes(rows,ls){let m=new Map();for(let r of rows){let k=key(r,ls);if(!m.has(k))m.set(k,[]);m.get(k).push(r)}return [...m.values()]}
function cover(lo,hi,L){let out=[];function go(a,b,l){if(b<=lo||hi<=a)return;if(lo<=a&&b<=hi){out.push([a,b,l]);return}let m=(a+b)/2;go(a,m,l-1);go(m,b,l-1)}go(0,2**L,L);return out}
function* product(arr,i=0,v=[]){if(i===arr.length){yield v;return}for(let a of arr[i])yield* product(arr,i+1,[...v,a])}
function inside(r,b){return r.mark.every((x,i)=>b[i][0]<=x&&x<b[i][1])}
function partition(k,L){let bs=[Array.from({length:k},()=>[0,2**L])];for(let s=0;s<5;s++){let i=rnd(bs.length),j=rnd(k),[lo,hi]=bs[i][j];if(hi-lo<=1)continue;let cut=lo+1+rnd(hi-lo-1),l=bs[i].map(x=>x.slice()),r=bs[i].map(x=>x.slice());l[j][1]=cut;r[j][0]=cut;bs.splice(i,1,l,r)}return bs}
const totals={rows:0,configurations:0,dyadicGroups:0,sampling:0,cover:0,boxEnergy:0,partition:0,TV:0};
for(let trial=0;trial<44;trial++){
 let a=[0];while(a.length<5+trial%4){let x=a[a.length-1]+1+rnd(18);while(!b3([...a,x]))x++;a.push(x)}
 let triples=[];for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++)triples.push({x:a[i]+a[j]+a[k],mark:[i,j,k],w:BigInt(1+rnd(5))});
 assert(new Set(triples.map(r=>r.x)).size===triples.length);totals.rows++;
 for(let mode=0;mode<2;mode++){
 let k=mode===0?3:2,L=3,rows=mode===0?triples:triples.filter(r=>r.mark[0]===0).map(r=>({...r,mark:r.mark.slice(1)}));
 let N=Math.max(...rows.map(r=>r.x))-Math.min(...rows.map(r=>r.x)),d=1+trial%5,Q=7,qs=[7,11,13].filter(q=>gcd(q,d)===1),D=(2*(L+1))**k;
 let c=rows.reduce((s,r)=>s+r.w*r.w,0n),spec=BigInt(4*d*Q*Q+13*N);
 let ds=qs.map(()=>0n),groupcount=0;
 for(let ls of levels(k,L)){
 let gs=boxes(rows,ls);assert(gs.reduce((s,g)=>s+g.length,0)===rows.length);
 for(let g of gs){let eg=qs.map(q=>energy(g,d,q).e);assert(eg.every(e=>e>=0n));let cg=g.reduce((s,r)=>s+r.w*r.w,0n);assert(eg.reduce((s,e)=>s+e,0n)<=spec*cg);totals.sampling++;eg.forEach((e,i)=>ds[i]+=e);groupcount++;}
 }
 assert(ds.reduce((s,e)=>s+e,0n)<=BigInt((L+1)**k)*spec*c);totals.dyadicGroups+=groupcount;
 for(let t=0;t<6;t++){
 let bs=partition(k,L),K=bs.length;
 for(let i=0;i<qs.length;i++){
 let q=qs[i],sum=0n,abs=0n;
 for(let box of bs){let sub=rows.filter(r=>inside(r,box));let cs=[...product(box.map(([lo,hi])=>cover(lo,hi,L)))];assert(cs.length<=D);assert(sub.every(r=>cs.filter(b=>inside(r,b)).length===1));totals.cover++;
 let e=energy(sub,d,q);let es=cs.reduce((s,b)=>s+energy(rows.filter(r=>inside(r,b)),d,q).e,0n);assert(e.e<=BigInt(cs.length)*es);totals.boxEnergy++;sum+=e.e;abs+=e.abs;}
 assert(sum<=BigInt(D)*ds[i]);totals.partition++;
 assert(abs*abs<=BigInt(K*q*q)*sum);totals.TV++;
 }
 }
 totals.configurations++;
 }
}
console.log(JSON.stringify(totals));
