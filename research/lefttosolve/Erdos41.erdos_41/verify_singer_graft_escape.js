'use strict';
function audit(q){
 const mod=x=>(x%q+q)%q;
 const f=q===5?[2,2,1,0]:q===7?[5,3,1,0]:q===11?[2,1,0,0]:q===13?[2,1,1,0]:null;
 if(!f)throw Error('expected 5, 7, 11, or 13');
 const one=[1,0,0,0],x=[0,1,0,0],v=(q+1)*(q*q+1),N=(q-1)*v;
 const sub=(a,b)=>a.map((x,i)=>mod(x-b[i])),scale=(a,s)=>a.map(x=>mod(x*s)),eq=(a,b)=>a.every((x,i)=>x===b[i]),zero=[0,0,0,0];
 function mul(a,b){const z=[0,0,0,0,0,0,0];for(let i=0;i<4;i++)for(let j=0;j<4;j++)z[i+j]+=a[i]*b[j];for(let i=6;i>=4;i--){const c=mod(z[i]);for(let j=0;j<4;j++)z[i-4+j]-=c*f[j]}return z.slice(0,4).map(mod)}
 function pow(a,e){let r=one;while(e){if(e%2)r=mul(r,a);e=Math.floor(e/2);if(e)a=mul(a,a)}return r}
 if(!eq(pow(x,N),one))throw Error('period');let fN=N;for(let p=2;p*p<=fN;p++)if(fN%p===0){if(eq(pow(x,N/p),one))throw Error('imprimitive');while(fN%p===0)fN/=p}if(fN>1&&eq(pow(x,N/fN),one))throw Error('imprimitive final prime');
 const coeffInv=Array.from({length:q},(_,a)=>{for(let i=1;i<q;i++)if(a*i%q===1)return i;return 0});
 const timesX=a=>sub([0,a[0],a[1],a[2]],scale(f,a[3]));
 const T=[x,pow(x,q),pow(x,q**2),pow(x,q**3)],rmap=[],perms=[];
 function perm(p){if(p.length===4){perms.push(p);return;}for(let j=0;j<4;j++)if(!p.includes(j))perm([...p,j])}
 perm([]);
 for(const p of perms){const [a,b,c,d]=p.map(i=>T[i]);const num=mul(sub(a,b),sub(c,d)),den=mul(sub(a,d),sub(c,b));rmap.push(mul(num,pow(den,N-1)))}
 if(rmap.some(r=>r.slice(1).every(x=>x===0)))throw Error('degenerate base cross-ratio');
 const record={q,poly:[...f,1],cross_ratio:rmap[0],singleton:0,proportional:0,curve_hits:0,largest_initial_bad_multiple:0};
 const L=[0];let u=one;
 for(let e=0;e<N;e++){if(u[1]===1&&u[2]===0&&u[3]===0)L.push(e%v);u=timesX(u)}
 if(new Set(L).size!==q+1)throw Error('chart size');
 const singleton=new Set();for(const a of L)for(const b of L)if(a!==b)singleton.add((a-b+v)%v);
 const bad=new Uint8Array(v);bad[0]=1;u=one;
 for(let e=1;e<v;e++){
  u=timesX(u);if(singleton.has(e)){record.singleton++;bad[e]=1;continue;}
  const images=[u,timesX(u),timesX(timesX(u))],r=images.findIndex(a=>a[3]!==0);if(r<0)throw Error('nontrivial scalar');
  const A=[],B=[];
  for(let j=0;j<3;j++)if(j!==r){const t=mod(images[j][3]*coeffInv[images[r][3]]),b=[0,0,0,0];b[j]=1;b[r]=mod(-t);B.push(b);A.push(sub(images[j],scale(images[r],t)))}
  const disc=a=>mod(a[1]*a[1]-4*a[0]*a[2]),quad=(a,b)=>[disc(a),mod(2*a[1]*b[1]-4*(a[0]*b[2]+a[2]*b[0])),disc(b)];
  const E=quad(...A),F=quad(...B),dp=E.every((a,i)=>E.every((b,j)=>mod(a*F[j]-b*F[i])===0));
  if(!dp)continue;record.proportional++;bad[e]=1;
  const U=[u,pow(u,q),pow(u,q*q),pow(u,q**3)];let ok=false;
  for(let k=0;k<perms.length;k++){const [a,b,c,d]=perms[k].map(i=>U[i]),ss=mul(a,c);
   if(!eq(ss,mul(b,d)))continue;const g=sub(ss,mul(a,b)),h=sub(a,b);
   if(eq(mul(mul(rmap[k],rmap[k]),mul(g,g)),mul(ss,mul(h,h)))){ok=true;break}}
  if(!ok)throw Error('uncovered bad pencil at '+e);
  record.curve_hits++;
 }
 for(let d=1;d<v;d++){let m=1;while(m<=12&&bad[m*d%v])m++;if(m<=12)record.largest_initial_bad_multiple=Math.max(record.largest_initial_bad_multiple,m-1)}
 const period=q*q+1, fibres=new Map();for(let i=0;i<L.length;i++)for(let j=i;j<L.length;j++){const s=(L[i]+L[j])%period;if(!fibres.has(s))fibres.set(s,[]);fibres.get(s).push([i,j])}
 const multiple=[...fibres].filter(([,a])=>a.length>1);if(multiple.length!==1)throw Error('expected unique nontrivial fibre');const [residue,edges]=multiple[0],covered=new Set();let loops=0;for(const [i,j] of edges){if(covered.has(i)||covered.has(j))throw Error('matching failure');covered.add(i);covered.add(j);if(i===j)loops++}if(covered.size!==q+1||![0,2].includes(loops))throw Error('incomplete matching');
 record.quadratic_projection={period,residue,pairs:edges.length,loops,maximum_sidon_subset:1+(q+1-loops)/2,matching:edges};return record;
}
if(typeof module!=='undefined'){module.exports={audit};if(require.main===module)console.log(JSON.stringify([5,7,11,13].map(audit),null,2))}
