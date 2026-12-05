export function saturateNonvectorFragments(g,initial) {
 const {N,D,add,sub,opp}=g,F=initial.length/N,slots=new Uint8Array(initial),allFrames=[],pivots=[];
 for(let a=1;a<N;a++)if(D[a]>=0){const b=sub(D[a],a);if(a<b)pivots.push([a,b]);}
 for(const h of g.hosts){const origin=[0,...h.space,...h.space.map(x=>opp[x])],owner=new Int16Array(N).fill(-1),cosets=[];
  for(let x=0;x<N;x++)if(owner[x]<0){const points=origin.map(q=>add(x,q));for(const p of points)owner[p]=cosets.length;cosets.push(points);}
  if(cosets.length!==81)throw Error('incorrect signed host space');allFrames.push({h,owner,cosets});
 }
 function rank(points){const piv=Array(7).fill(null),origin=points[0];let r=0;
  for(const x of points){const v=Array.from({length:7},(_,i)=>Math.floor(sub(x,origin)/3**i)%3);
   for(let i=0;i<7;i++){if(!v[i])continue;if(!piv[i]){const c=v[i];piv[i]=v.map(x=>x*c%3);r++;break;}const c=v[i];for(let j=i;j<7;j++)v[j]=(v[j]+6-c*piv[i][j])%3;}
  }return r;
 }
 const ranks=Array(8).fill(0);let newPositive=0,newExterior=0;
 for(let f=0;f<F;f++){const st=slots.subarray(f*N,(f+1)*N),base=[];for(let p=0;p<N;p++)if(st[p]===1)base.push(p);
  const initialRank=rank(base);if(initialRank<4)throw Error('unproved nonvector base '+f);ranks[initialRank]++;const steps=[];
  let changed=true,conflict=null;function put(p,label,why){if(conflict||st[p]===label)return;if(st[p]){conflict={fragment:f,point:p,observed:st[p],deduced:label,why,steps:steps.slice()};return;}st[p]=label;changed=true;if(label===1)newPositive++;else newExterior++;steps.push([p,label,why]);}
  while(changed&&!conflict){changed=false;const P=[];for(let p=0;p<N;p++)if(st[p]===1)P.push(p);
   if(P.length>27)return {conflict:{fragment:f,kind:'28 points',points:P.slice(0,28),steps},newPositive,newExterior};
   for(const a of P){for(const[u,v]of pivots){const b=add(a,u),c=add(a,v);if(st[b])put(c,st[b],['native line',a,b]);if(st[c])put(b,st[c],['native line',a,c]);if(conflict)break;}if(conflict)break;}
   if(conflict)break;
   for(const {h,owner,cosets}of allFrames){const groups=new Map;for(const x of P){const k=owner[x];if(!groups.has(k))groups.set(k,[]);groups.get(k).push(x);}
    for(const[k,V]of groups){if(V.length<2)continue;const a=V[0],b=V[1],t=D[sub(a,b)];if(t<0)throw Error('line in fixed host missing');const c=sub(t,add(a,b));
     put(c,1,['intersection third',h.support,h.id,a,b]);for(const p of cosets[k])if(p!==a&&p!==b&&p!==c)put(p,2,['exact vector intersection',h.support,h.id,a,b]);if(conflict)break;}if(conflict)break;}
   if(P.length===27)for(let x=0;x<N;x++)if(!P.includes(x))put(x,2,['full plane']);
  }
  if(conflict)return{conflict,newPositive,newExterior};
 }
 return {conflict:null,slots,newPositive,newExterior,ranks};
}
export function physicallySupportedOrbits(g,flags,positive){
 const {N,rep,sub,add}=g,m=new Uint8Array(positive),has=(q,t)=>!!(m[(q*N+t)>>3]&(1<<((q*N+t)&7))),clear=(q,t)=>{const k=q*N+t;m[k>>3]&=~(1<<(k&7));};
 let initiallyInvalid=0;
 for(let q=1;q<N;q++)if(rep[q]===q)for(let t=1;t<N;t++)if(has(q,t)){const a=rep[add(q,t)],b=rep[sub(q,t)];if(!a||!b||a===b||a===q||b===q||!has(a,t)||!has(b,t)){clear(q,t);initiallyInvalid++;}}
 const evidence=[],F=flags.length/N;
 for(let f=0;f<F;f++){const A=[],E=[];for(let x=0;x<N;x++){const st=flags[f*N+x];if(st===1)A.push(x);else if(st===2)E.push(x);}
  for(let j=1;j<A.length;j++)for(let i=0;i<j;i++){const a=A[i],b=A[j],q=rep[sub(a,b)],ab=add(a,b);
   for(const x of E){const t=add(ab,x);if(!has(q,t))continue;const ds=t?[q,rep[sub(a,x)],rep[sub(b,x)]]:[q];if(ds.some(d=>!has(d,t)))throw Error('whole orbit was not initially supported');
    for(const d of ds)clear(d,t);evidence.push([f,a,b,x,t,Math.min(...ds)]);}
  }
 }
 const emptyAxes=[];for(let d=1;d<N;d++)if(d===rep[d]){let filled=false;for(let t=0;t<N&&!filled;t++)filled=has(d,t);if(!filled)emptyAxes.push(d);}
 return{positive:m,initiallyInvalid,evidence,emptyAxes};
}
