function experiment(){
const mod=(x,p)=>(x%p+p)%p,N=(x,y)=>x*x-x*y+y*y,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const scopes=[{ps:[7,13,19,31],qs:[3,5,8,12],n:32,R:35},{ps:[7,13,19,31],qs:[3,5,8,12],n:96,R:60},{ps:[7,13,19,31,61],qs:[2,4,6,10,20],n:64,R:65},{ps:[7,13,19,31,61],qs:[3,5,8,12,24],n:128,R:85},{ps:[7,13,61,67,127,139],qs:[3,5,24,27,50,55],n:64,R:100},{ps:[7,13,61,67,127,139],qs:[3,5,24,27,50,55],n:128,R:125}];
let rows=[];
for(let si=0;si<scopes.length;si++){
const {ps,qs,n,R}=scopes[si],roots=ps.map(p=>Array.from({length:p},(_,x)=>x).filter(x=>mod(x*x+x+1,p)===0)),P=ps.reduce((a,b)=>a*b,1);
let pts=[];for(let x=-Math.ceil(2*R/Math.sqrt(3));x<=Math.ceil(2*R/Math.sqrt(3));x++)for(let y=-Math.ceil(2*R/Math.sqrt(3));y<=Math.ceil(2*R/Math.sqrt(3));y++){let L=N(x,y);if(L<=R*R)pts.push({x,y,L,r:ps.map((p,i)=>roots[i].map(t=>mod(x+t*y,p)))})}
pts.sort((a,b)=>a.L-b.L||a.x-b.x||a.y-b.y);pts.forEach((z,i)=>z.id=i);
for(let seed=1;seed<=2;seed++){
let state=100003*(si+1)+7919*seed;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state/4294967296*n)};
let sets=ps.map((p,i)=>[0,1].map(()=>{let s=new Set;while(s.size<qs[i])s.add(rnd(p));return s}));
const get=()=>pts.filter(z=>z.r.every(([u,v],i)=>sets[i][0].has(u)!==sets[i][1].has(v)));
const d=(a,b)=>N(a.x-b.x,a.y-b.y);
function palette(A,B){let h=new Map;for(let a of A)for(let b of B){let L=d(a,b);h.set(L,(h.get(L)||0)+1)}return h}
function init(W,prev){let a=[],b=[],u=[];let ca=new Set(prev?.A.map(z=>z.id)||[]),cb=new Set(prev?.B.map(z=>z.id)||[]);for(let z of W.slice(0,2*n)){if(ca.has(z.id))a.push(z);else if(cb.has(z.id))b.push(z);else u.push(z)}for(let z of u)(a.length<n?a:b).push(z);return {A:a,B:b,h:palette(a,b)}}
let pool=get();if(pool.length<2*n)throw Error("small pool "+si);
let s=init(pool),initialK=s.h.size,initialR2=pool[2*n-1].L;
function improve(s,pool,steps,allowHoles){let {A,B,h}=s,ids=new Set([...A,...B].map(z=>z.id));let accepted=0;
function upd(L,k){let v=(h.get(L)||0)+k;if(v<0)throw Error("negative");if(v)h.set(L,v);else h.delete(L)}
for(let t=0;t<steps;t++){let i=rnd(n),j=rnd(n),a=A[i],b=B[j],old=h.size;
if(allowHoles&&rnd(3)!==0){let side=rnd(2),C=side?B:A,E=side?A:B,idx=rnd(n),z=C[idx],w=pool[rnd(Math.min(pool.length,Math.ceil(2.5*n)))];if(ids.has(w.id))continue;for(let v of E){upd(d(z,v),-1);upd(d(w,v),1)}if(h.size<old||(h.size===old&&w.L<=z.L)){C[idx]=w;ids.delete(z.id);ids.add(w.id);accepted++}else for(let v of E){upd(d(w,v),-1);upd(d(z,v),1)}
}else{for(let k=0;k<n;k++){if(k!==j){upd(d(a,B[k]),-1);upd(d(b,B[k]),1)}if(k!==i){upd(d(A[k],b),-1);upd(d(A[k],a),1)}}if(h.size<=old){A[i]=b;B[j]=a;accepted++}else for(let k=0;k<n;k++){if(k!==j){upd(d(b,B[k]),-1);upd(d(a,B[k]),1)}if(k!==i){upd(d(A[k],a),-1);upd(d(A[k],b),1)}}}
}let h2=palette(A,B);if(h2.size!==h.size||[...h2].some(([L,v])=>h.get(L)!==v))throw Error("hist");return accepted}
function save(kind,meta){let {A,B,h}=s,rad2=Math.max(...A.map(z=>z.L),...B.map(z=>z.L));rows.push({si,seed,kind,ps,qs,roots,P,R,n,initialK,initialR2,K:h.size,radius2:rad2,primitive:[...h.keys()].reduce(gcd,0),smallPrimes:ps.filter(p=>p*p<=4*rad2).length,activePrimes:ps.filter(p=>[...h.keys()].some(L=>L%p===0)),sets:sets.map(x=>x.map(y=>[...y].sort((a,b)=>a-b))),A:A.map(z=>[z.x,z.y]),B:B.map(z=>[z.x,z.y]),palette:[...h.keys()].sort((a,b)=>a-b),...meta})}
let a=improve(s,pool,1200,false);save("nearest-color",{accepted:a});
let b=improve(s,pool,2400,true);save("joint-holes",{accepted:b});
let offsetAccept=0;
for(let k=0;k<70;k++){let i=rnd(ps.length),j=rnd(2),v=rnd(ps[i]),S=sets[i][j],old=[...S][rnd(S.size)];if(S.has(v))continue;S.delete(old);S.add(v);let W=get();if(W.length<2*n){S.delete(v);S.add(old);continue}
let candidate=init(W,s);improve(candidate,W,160,true);
let rad=s=>Math.max(...s.A.map(z=>z.L),...s.B.map(z=>z.L));if(candidate.h.size<s.h.size||(candidate.h.size===s.h.size&&rad(candidate)<=rad(s))){s=candidate;pool=W;offsetAccept++}else{S.delete(v);S.add(old)}}
let c=improve(s,pool,2400,true);save("palette-offsets",{accepted:c,offsetAccept});
}
}
return {scopes,rows};
}
console.log(JSON.stringify(experiment(),null,2));
