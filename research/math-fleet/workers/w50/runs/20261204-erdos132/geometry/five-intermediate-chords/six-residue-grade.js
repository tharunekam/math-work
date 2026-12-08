'use strict';
const {pd,pm,pp,modp}=require('../six-higher-eight-pin-curve-sieve.js');
function sixResidueGrade(B,records,at=37,lineCap=3){
 const byFactor=new Map(),wild=records.filter(z=>z.wild).map(z=>z.id),threshold=17-5-lineCap*B.weakAxes,out=[];
 if(wild.length>=threshold)throw Error('unconditional wildcard population');
 for(const r of records)for(const f of r.factors||[]){if(!byFactor.has(f))byFactor.set(f,[]);byFactor.get(f).push(r.id);}
 for(const [tag,measured] of byFactor){
  const ids=[...wild,...measured];if(ids.length<threshold)continue;
  const f=tag.split(',').map(Number),d=f.length-1,P=65521n,rem=p=>pd(p,f)[1],mul=(a,b)=>rem(pm(a,b)),sub=(a,b)=>pp(a,b,-1),add=pp;
  const size=P**BigInt(d),power=(a,n)=>{let r=[1];if(n<0n)n=(n%(size-1n)+size-1n)%(size-1n);while(n){if(n&1n)r=mul(r,a);a=mul(a,a);n>>=1n;}return r;};
  const u=[at],v=rem([0,1]),cache=new Map(),term=(x,y)=>{const k=x+','+y;if(!cache.has(k))cache.set(k,mul(power(u,BigInt(x)),power(v,BigInt(y))));return cache.get(k);};
  function ev(a){let r=[];for(const [k,c] of a){const [x,y]=B.K.unpack(k);r=add(r,term(x,y).map(z=>modp(z*Number(c%P))));}return r;}
  const pins=B.pins.map(([x,y])=>[term(x,y),term(-x,-y)]),points=pins.slice(),skips=[];
  for(const id of ids){const z=B.build(B.records[id]),[X,Y,h]=z.coord.map(ev);if(!h.length){skips.push(id);continue;}const ih=power(h,size-2n);points.push([mul(X,ih),mul(Y,ih)]);}
  const pool=new Map();function label(a,b){const h=mul(sub(a[0],b[0]),sub(a[1],b[1])).join();if(!pool.has(h))pool.set(h,pool.size);return pool.get(h);}
  const edges=points.map((p,i)=>points.slice(0,i).map(q=>label(p,q))),base=new Set(edges.slice(0,5).flat()),slots=Array.from({length:points.length-5},(_,k)=>k+5);
  let maximum=5;function rec(used,start,pal){maximum=Math.max(maximum,used.length);for(let j=start;j<slots.length;j++){if(used.length+slots.length-j<=maximum)break;const i=slots[j],N=new Set(pal);for(const a of used)N.add(edges[i][a]);if(N.size<=8)rec([...used,i],j+1,N);}}
  rec([0,1,2,3,4],0,base);const bound=maximum+skips.length+lineCap*B.weakAxes;
  out.push({factor:tag,rows:ids.length,skips,maximum,bound,...(bound>=17?{ids}:{})});
 }
 return {records:B.records.length,lineCap,threshold,wild,at,atoms:byFactor.size,qualified:out.length,maximum:Math.max(16,...out.map(q=>q.bound)),open:out.filter(v=>v.bound>=17),rows:out};
}
module.exports={sixResidueGrade};
