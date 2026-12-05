function optimizer(P, opt={}){
 const {C,N,w}=P, cap=opt.groupLimit??12000;
 const groups=[];
 for(let j=0;j<C.length;){const A=C[j++],B=j<C.length&&A.width*C[j].width<=cap?C[j++]:null,E=B&&j<C.length&&A.width*B.width*C[j].width<=cap?C[j++]:null;const as=A.width,bs=B?.width??1,es=E?.width??1;
  groups.push({A,B,E,as,bs,es,u:new Float64Array(as),v:new Float64Array(bs),z:new Float64Array(es),uv:B?new Float64Array(as*bs):null,uz:E?new Float64Array(as*es):null,vz:E?new Float64Array(bs*es):null,tri:E?new Float64Array(as*bs*es):null,S:new Float64Array(as*bs*es)});}
 const y=new Float64Array(N).fill(1),vsum=new Float64Array(N).fill(1),gradient=new Float64Array(N);
 let best=null;
 function groupPass(H, grad,t){let upper=0;for(const G of groups){const {A,B,E,as,bs,es,u,v,z,uv,uz,vz,tri,S}=G,L=A.L,M=B?.L,K=E?.L;
  for(const a of [u,v,z,uv,uz,vz,tri])if(a)a.fill(0);
  if(E)for(let i=0;i<N;i++){let a=L[i],b=M[i],c=K[i],h=H[i];u[a]+=h;v[b]+=h;z[c]+=h;uv[a*bs+b]+=h;uz[a*es+c]+=h;vz[b*es+c]+=h;tri[(a*bs+b)*es+c]+=h;}
  else if(B)for(let i=0;i<N;i++){let a=L[i],b=M[i],h=H[i];u[a]+=h;v[b]+=h;uv[a*bs+b]+=h;}
  else for(let i=0;i<N;i++)u[L[i]]+=H[i];
  let mx=0;
  if(E)for(let a=0;a<as;a++)for(let b=0;b<bs;b++){const U=u[a]+v[b]-uv[a*bs+b];for(let c=0;c<es;c++){let k=(a*bs+b)*es+c;mx=Math.max(mx,S[k]=U+z[c]-uz[a*es+c]-vz[b*es+c]+tri[k]);}}
  else if(B)for(let a=0;a<as;a++)for(let b=0;b<bs;b++){let k=a*bs+b;mx=Math.max(mx,S[k]=u[a]+v[b]-uv[k]);}
  else {S.set(u);for(let a of S)mx=Math.max(mx,a);}upper+=mx;if(!grad)continue;
  const tau=Math.max(.12,mx*(opt.tau??.018)/Math.sqrt(1+.06*t));let sum=0;
  for(let k=0;k<S.length;k++)sum+=(S[k]=S[k]<mx-25*tau?0:Math.exp((S[k]-mx)/tau));
  for(let k=0;k<S.length;k++)S[k]/=sum;
  if(E){for(const a of[u,v,z,uv,uz,vz])a.fill(0);for(let a=0;a<as;a++)for(let b=0;b<bs;b++)for(let c=0;c<es;c++){let s=S[(a*bs+b)*es+c];u[a]+=s;v[b]+=s;z[c]+=s;uv[a*bs+b]+=s;uz[a*es+c]+=s;vz[b*es+c]+=s;}
   for(let i=0;i<N;i++){let a=L[i],b=M[i],c=K[i];gradient[i]+=u[a]+v[b]+z[c]-uv[a*bs+b]-uz[a*es+c]-vz[b*es+c]+S[(a*bs+b)*es+c];}}
  else if(B){u.fill(0);v.fill(0);for(let a=0;a<as;a++)for(let b=0;b<bs;b++){let s=S[a*bs+b];u[a]+=s;v[b]+=s;}for(let i=0;i<N;i++){let a=L[i],b=M[i];gradient[i]+=u[a]+v[b]-S[a*bs+b];}}
  else for(let i=0;i<N;i++)gradient[i]+=S[L[i]];
 }return upper;}
 function check(Y,t){const H=Uint32Array.from(Y,x=>Math.max(1,Math.round(x*4096))),hs=Uint32Array.from(H).sort();let capacity=groupPass(H,false,0),total=0;for(let v of H)total+=v;for(let k=Math.max(0,N-w);k<N;k++)capacity+=hs[k];const ratio=capacity/total;if(!best||ratio<best.ratio)best={total,capacity,ratio,t,H};}
 check(y,0);let rounds=opt.rounds??80;
 for(let t=1;t<=rounds&&best.ratio>=1;t++){gradient.fill(0);groupPass(y,true,t);const ys=Float64Array.from(y).sort(),threshold=ys[Math.max(0,N-w)],tau=Math.max(.001,.10*Math.min(3,threshold)/Math.sqrt(1+t*.015));let a=threshold-7*tau,b=threshold+7*tau;
 for(let j=0;j<10;j++){let z=(a+b)/2,s=0;for(let i=0;i<N;i++)s+=1/(1+Math.exp(Math.min(45,(z-y[i])/tau)));if(s>w)a=z;else b=z;}
 const eta=(opt.eta??.9)/Math.sqrt(1+.03*t),z=(a+b)/2;let sum=0;for(let i=0;i<N;i++){gradient[i]+=1/(1+Math.exp(Math.min(45,(z-y[i])/tau)));sum+=(y[i]*=Math.exp(-eta*gradient[i]));}
 for(let i=0;i<N;i++){y[i]*=N/sum;vsum[i]+=(y[i]-vsum[i])/(t+1);}if(t%5===0||t===rounds){check(y,t);if(!opt.noavg)check(vsum,t);}}
 return best;}
function prepare(V,ps,free){const M=new Map;for(const s of ps){const q=BigInt(s),tags=new Map,L=new Uint16Array(V.length);for(let i=0;i<V.length;i++){let r=V[i]%q;if(!tags.has(r))tags.set(r,tags.size);L[i]=tags.get(r);}M.set(String(q),{q:String(q),L,width:tags.size,tags});}return {M,V,free};}
function restrict(A,fixed,limit=4){const I=[],J=Object.entries(fixed).map(([q,r])=>{let c=A.M.get(q);if(!c)throw Error('fixed missing '+q);return[c.L,c.tags.get(BigInt(r))];});for(let i=0;i<A.V.length;i++)if(J.every(([L,r])=>L[i]!==r))I.push(i);
let w=A.free,C=[];for(const [q,c]of A.M){if(Object.hasOwn(fixed,q))continue;let levels=new Uint16Array(c.width),remap=new Uint16Array(c.width),L=new Uint16Array(I.length),width=0,mx=0;
  for(let j=0;j<I.length;j++){let v=c.L[I[j]];if(!levels[v])remap[v]=width++;mx=Math.max(mx,++levels[v]);L[j]=remap[v];}
  if(mx<=limit)w+=mx;else C.push({L,width,max:mx,q});}C.sort((a,b)=>+a.q-+b.q);return{C,w,N:I.length};}
function leaf(A,fixed,opt={}){const P=restrict(A,fixed),B=optimizer(P,opt);let hash=2166136261,maxWeight=0;for(let x of B.H){maxWeight=Math.max(maxWeight,x);hash=Math.imul(hash^x,16777619)>>>0;}return {fixed,N:P.N,free:P.w,columns:P.C.length,t:B.t,hash,maxWeight,minSurvivors:Math.max(0,Math.ceil((B.total-B.capacity)/maxWeight)),capacity:B.capacity,total:B.total};}
function implied(A,q,fixed){const p=Number(q),x=Object.assign({},fixed);if(!A.M.has(String(p)))return [x];const result=[];for(let r=0;r<p;r++)result.push({...x,[p]:r});return result;}
function resolve(A,first,opt={}){const q0=(opt.fallback??[11,13,17,19,23]).filter(q=>A.M.has(String(q))&&!Object.hasOwn(first,q));const leaves=[];let dead=0,nodes=0;
 function visit(fixed,i){nodes++;const result=leaf(A,fixed,{rounds:opt.rounds??40,groupLimit:opt.groupLimit??12000,noavg:true});if(result.capacity<result.total){leaves.push(result);return true;}
 if(i>=q0.length){leaves.push(result);dead++;return false;}const group=implied(A,q0[i],fixed);for(const a of group){if(!visit(a,i+1))return false;}return true;}
 let ok=visit(first,0);return{ok,nodes,dead,leaves};}
function foldRows(rows){return rows.reduce((a,v)=>({nodes:a.nodes+v.nodes,ok:a.ok&&v.ok,leaves:a.leaves+v.leaves.length,worst:Math.max(a.worst,...v.leaves.map(l=>l.capacity/l.total))}),{nodes:0,ok:true,leaves:0,worst:0});}
function validate(){
 let seed=6997409;const rng=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;};let n=0;
 for(let k=0;k<400;k++){const N=5+rng()%32, m=1+rng()%6,w=rng()%Math.min(5,N);let C=[];for(let j=0;j<m;j++){let width=1+rng()%5,L=Uint16Array.from({length:N},()=>rng()%width);C.push({L,width});}
 const cap=4+rng()%26,B=optimizer({N,C,w},{rounds:k%3,groupLimit:cap,noavg:true});
 let h=B.H,expected=Uint32Array.from(h).sort().slice(N-w).reduce((u,v)=>u+v,0);let js=0;while(js<C.length){const grp=[C[js++]];if(js<C.length&&grp[0].width*C[js].width<=cap){grp.push(C[js++]);if(js<C.length&&grp[0].width*grp[1].width*C[js].width<=cap)grp.push(C[js++]);}let best=0;
 const rec=(a)=>{if(a.length===grp.length){let v=0;for(let i=0;i<N;i++)if(a.some((x,j)=>grp[j].L[i]===x))v+=h[i];best=Math.max(best,v);return;}for(let z=0;z<grp[a.length].width;z++)rec([...a,z]);};rec([]);expected+=best;}
 if(expected!==B.capacity||h.reduce((a,b)=>a+b,0)!==B.total)throw Error("miscompare "+k);n++;}return n;}
export { prepare, restrict, optimizer, leaf, resolve, implied, validate };
if (process.argv[2] === "--self-test") console.log(JSON.stringify({matrices:validate()}));
