function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
}

function rigidSystem(U){
 const mod=x=>(x%7+7)%7,inv=[0,1,4,5,2,3,6],row=Array(107).fill(null),log=[],C=[];let bad=false,used=0;let edges=Array.from({length:49},(_,i)=>Array.from({length:49},(_,j)=>{
 const x=i%7-j%7,y=Math.floor(i/7)-Math.floor(j/7),L=x*x+y*y,h=mod(L);return U.includes(h)?[mod(2*x),mod(2*y),h,mod((L-h)/7)]:null
 }));
 function rollback(pos){while(log.length>pos)row[log.pop()]=null}
 function add(v){const prev=log.length,prior={prev,bad,used},m=C.length,p=7+2*m,n=p+2;for(let j=0;j<m;j++){
  const edge=edges[v][C[j]];if(!edge)continue;const [a,b,h,rhs]=edge;used|=1<<h;const q=7+2*j,R=new Uint8Array(n);
  R[0]=rhs;R[h]=6;R[p]=a;R[p+1]=b;R[q]=a?7-a:0;R[q+1]=b?7-b:0;
  let found=false;for(let i=n-1;i>0;i--){const t=R[i];if(!t)continue;const S=row[i];
   if(!S){const k=inv[t];if(k!==1)for(let l=0;l<=i;l++)R[l]=R[l]*k%7;row[i]=R;log.push(i);found=true;break}
   for(let l=0;l<i;l++)R[l]=(R[l]+49-t*S[l])%7;
  }
  if(!found&&R[0])bad=true
 }const colours=used.toString(2).split('1').length-1;if(bad&&log.length===2*(m+1)+colours-4){rollback(prev);bad=prior.bad;used=prior.used;return -1}C.push(v);return prior}
 function remove(prior){C.pop();rollback(prior.prev);bad=prior.bad;used=prior.used}return {add,remove,C}
}
function affineSystem(U){
 const F=field7(),inU=Array(7).fill(false);U.forEach(h=>inU[h]=true);const C=[],idx=new Int8Array(49).fill(-1),basis=[],log=[],iv=[0,1,4,5,2,3,6],mod=t=>(t%7+7)%7;
 const adj=Array.from({length:49},(_,i)=>Array.from({length:49},(_,j)=>inU[F.norm(F.sub(i,j))]));const fourth=Array.from({length:49},(_,t)=>Array.from({length:49},(_,p)=>Array.from({length:49},(_,q)=>{
  if(!adj[t][p]||!adj[t][q])return -1;const v=F.sub(p,t),w=F.sub(q,t);if(mod(v%7*Math.floor(w/7)-w%7*Math.floor(v/7))===0)return -1;return F.add(p,w)
 })));
 function undo(k){while(log.length>k)basis[log.pop()]=null}
 function add(t){const k=C.length,mark=log.length;for(let i=0;i<k;i++)if(adj[t][C[i]])for(let j=0;j<i;j++){
 const p=C[i],q=C[j],r=fourth[t][p][q];if(r<0||idx[r]<0)continue;
 let R=new Uint8Array(k+3);R[2+k]=1;R[2+idx[r]]=1;R[2+i]=6;R[2+j]=6;
 R[0]=mod((t%7+r%7-p%7-q%7)/7);R[1]=mod((Math.floor(t/7)+Math.floor(r/7)-Math.floor(p/7)-Math.floor(q/7))/7);
 let found=false;for(let l=k+2;l>=2;l--)if(R[l]){const a=R[l],S=basis[l];if(!S){const u=iv[a];if(u!==1)for(let b=0;b<=l;b++)R[b]=R[b]*u%7;basis[l]=R;log.push(l);found=true;break}
 for(let b=0;b<l;b++)if(S[b])R[b]=(R[b]+49-a*S[b])%7}
 if(!found&&(R[0]||R[1])){undo(mark);return -1}
 }idx[t]=k;C.push(t);return mark}
 function remove(mark){idx[C.pop()]=-1;undo(mark)}
 return {C,add,remove,basis,log};
}
function clauseXL(P,initial,cap=3){
 const m=x=>(x%7+7)%7,inv=[0,1,4,5,2,3,6],D=P[0][0].length-1,free=Array.from({length:D},(_,i)=>i).filter(i=>!initial[i]),dim=free.length;
 if(dim>54)return {bad:false,dim};let polis=[];
 function linear(t){let l=[];if(t[D])l.push([[],t[D]]);for(let f=0;f<dim;f++)if(t[free[f]])l.push([[f],t[free[f]]]);return l}
 for(const [a,b] of P){const A=linear(a),B=linear(b),s=new Map();for(let [pq,w]of A)for(let [qr,v]of B){const key=pq.concat(qr).sort((x,y)=>x-y).join(',');s.set(key,m((s.get(key)||0)+w*v))}const T=[...s].filter(x=>x[1]).map(([k,w])=>[k?k.split(',').map(Number):[],w]);if(T.length)polis.push(T)}
 const stats=[];
 for(let deg=2;deg<=cap;deg++){const ids=new Map([['',0]]),base=[],bs=[...Array(dim)].map((_,k)=>[k]),multipliers=[[]];if(deg>=3)multipliers.push(...bs);if(deg>=4)for(let i=0;i<dim;i++)for(let j=i;j<dim;j++)multipliers.push([i,j]);
 const rows=new Map();let rank=0,ops=0;const seen=new Set();
 for(const mono of multipliers)for(const pp of polis){
   let s=new Map();for(let [msg,c] of pp){const k=msg.concat(mono).sort((a,b)=>a-b).join(',');if(!ids.has(k))ids.set(k,ids.size);s.set(ids.get(k),c)}
   for(;;){let j=-1;for(const k of s.keys())if(k>j)j=k;if(j<0)break;if(j===0)return {bad:true,deg,dim,rank,ops};
     const a=s.get(j),row=rows.get(j);if(!row){const iv=inv[a];for(const [k,v] of s)s.set(k,m(iv*v));rows.set(j,s);rank++;break}
     ops+=row.size;for(const [k,v]of row){const t=m((s.get(k)||0)-a*v);if(t)s.set(k,t);else s.delete(k)}
   }
 }
 stats.push({deg,rank,ops,mons:ids.size})
 }
 return {bad:false,dim,stats}
}
function singletonQuad(C,B,limit=4000,deg=2){
 const F=sharedField,c=C.length,mod=(x,n=7)=>(x%n+n)%n,list=Array.from({length:c},(_,i)=>i),ix=new Int8Array(49).fill(-1),A=[],iv7=[0,1,4,5,2,3,6],iv49=sharedInverses;
 C.forEach((z,i)=>ix[z]=i);
 for(let t=0;t<c;t++)for(let j=t+1;j<c;j++)for(let i=j+1;i<c;i++){
 const p=C[i],q=C[j],v=F.sub(p,C[t]),u=F.sub(q,C[t]);if(B[F.norm(u)]!==1||B[F.norm(v)]!==1||!mod((u%7)*Math.floor(v/7)-(v%7)*Math.floor(u/7)))continue;
 const k=ix[F.add(p,u)];if(k<=t)continue; const row=new Uint8Array(c);row[t]=row[k]=1;row[i]=row[j]=48;row[0]=0;A.push(row)
 }
 const piv=[];for(let j=1;j<c;j++){let l=piv.length,r=l;while(r<A.length&&!(A[r][j]%7))r++;if(r===A.length)continue;
 [A[l],A[r]]=[A[r],A[l]];const k=iv49[A[l][j]];for(let v=1;v<c;v++)A[l][v]=A[l][v]*k%49;
 for(let i=0;i<A.length;i++)if(i!==l&&A[i][j]){const a=A[i][j];for(let v=1;v<c;v++)A[i][v]=mod(A[i][v]-a*A[l][v],49)}
 piv.push(j)}
 const free=list.filter(i=>i>0&&!piv.includes(i)),p=free.length,q=p*(p+1)/2,vars=Array.from({length:c},()=>new Uint8Array(p)),z=[];
 free.forEach((j,k)=>vars[j][k]=1);
 piv.forEach((j,i)=>free.forEach((v,k)=>vars[j][k]=mod(-A[i][v],49)));
 for(let i=0;i<p;i++)for(let j=0;j<=i;j++)z.push(F.dot(F.sub(C[free[i]],C[0]),F.sub(C[free[j]],C[0])));
 const lab=Array.from({length:7},()=>[]);for(let h=1;h<7;h++)if(B[h]<=2)for(let n=0;n<B[h];n++){lab[h].push(z.length);z.push(h)}
 const D=z.length,rows=Array(D),logs=[],clauses=[],seen=Array(7).fill(false);
 function red(t){for(let i=D-1;i>=0;i--)if(t[i]&&rows[i]){const k=t[i],s=rows[i];for(let j=0;j<=i;j++)if(s[j])t[j]=mod(t[j]-k*s[j]);t[D]=mod(t[D]-k*s[D])}let i=D-1;while(i>=0&&!t[i])i--;return i}
 function ins(s){const t=s.slice();let i=red(t);if(i<0)return !t[D];const k=iv7[t[i]];for(let j=0;j<=D;j++)t[j]=mod(t[j]*k);rows[i]=t;logs.push(i);return true}
 function undo(k){while(logs.length>k)rows[logs.pop()]=null}
 for(let u=0;u<c;u++)for(let v=0;v<u;v++){
  const h=F.norm(F.sub(C[u],C[v]));if(!lab[h].length)continue;
  const T=new Uint8Array(D+1);let l=0,cons=-h;
  for(let i=0;i<p;i++){let a=mod(vars[u][i]-vars[v][i],49);for(let j=0;j<=i;j++){let b=mod(vars[u][j]-vars[v][j],49),coef=(i===j?1:2)*a*b%49;cons+=coef*z[l];T[l++]=coef%7}}
  if(mod(cons))throw Error("residue misses");
  T[D]=mod(cons/7);const opt=lab[h].map(id=>{let s=T.slice();s[id]=6;return s});
  if(opt.length===1||!seen[h]){seen[h]=true;if(!ins(opt[0]))return {ok:false,p,D,kind:'forced'}}else clauses.push(opt);
 }
 let nodes=0,capped=false;
 function solve(P){if(++nodes>limit){capped=true;return true}const mark=logs.length;
 for(;;){let Q=[],change=false,score=1e9,pick;
 for(const [aa,bb] of P){const a=aa.slice(),b=bb.slice(),i=red(a),j=red(b);if(i<0&&!a[D]||j<0&&!b[D])continue;
 if(i<0&&j<0){undo(mark);return false}if(i<0||j<0){if(!ins(i<0?bb:aa))throw Error('unit');change=true;continue}
 Q.push([a,b]);let nz=0;for(let k=0;k<D;k++)if(a[k]||b[k])nz++;if(nz<score){score=nz;pick=[a,b]}}
 if(!Q.length){undo(mark);return true}if(change){P=Q;continue}
 if(D-logs.length<42&&deg>=2){const xl=clauseXL(Q,rows,deg);if(xl.bad){undo(mark);return false}}
 const k=logs.length;for(const t of pick){if(ins(t)&&solve(Q)){undo(mark);return true}undo(k)}undo(mark);return false}
 }
 return {ok:solve(clauses),capped,nodes,p,D}
}
const sharedField=field7(), sharedInverses=Array.from({length:49},(_,a)=>{for(let j=1;j<49;j++)if(a*j%49===1)return j;return 0});
function liftSystem(U){
 const A=affineSystem(U),L=rigidSystem(U),S=[0,...[1,2,3,4,5,6].map(h=>U.includes(h)?1:3)],memo=new Map(),bits=Array.from({length:49},(_,i)=>1n<<BigInt(i));let mask=0n,probes=0,denied=0;
 function add(v){const a=A.add(v);if(a===-1)return -1;const l=L.add(v);if(l===-1){A.remove(a);return -1}
 const k=A.C.length,key=mask|bits[v];if((k>=9&&k-A.log.length<=7)||(U.join("")==="3456"&&k>=15)){let ok=memo.get(key);
  if(ok===undefined){probes++;ok=singletonQuad(A.C,S,1,0).ok;if(memo.size<350000)memo.set(key,ok);if(!ok)denied++}
  if(!ok){A.remove(a);L.remove(l);return -1}}
 mask=key;return {a,l,v}}
 function remove({a,l,v}){A.remove(a);L.remove(l);mask^=bits[v]}
 return {C:A.C,add,remove,stats:()=>({probes,denied})}
}
function extendLift(U,root,goal,limit){
const s=liftSystem(U);let nodes=0,tests=0,witness=null,capped=false,max=0,grads={};
for(const r of root)if(s.add(r)===-1)return {rootInvalid:true};
function test(v){tests++;const u=s.add(v);if(u===-1)return false;s.remove(u);return true}
function rec(P){if(++nodes>limit){capped=true;return true}let c=s.C.length;grads[c]=1+(grads[c]||0);max=Math.max(max,c);if(c>=goal){witness=s.C.slice();return true}if(c+P.length<goal)return false;
 let order=[],bounds=[],b=0,Q=P;
 while(Q.length){let colour=[],next=[];b++;for(const v of Q){let same=true;if(c>=4&&colour.length){let u=s.add(v);for(const w of colour)if(test(w)){same=false;break}s.remove(u)}else same=!colour.length;
   if(same){colour.push(v);order.push(v);bounds.push(b)}else next.push(v)}Q=next}
 for(let i=order.length-1;i>=0;i--){if(c+bounds[i]<goal)return false;const v=order[i],u=s.add(v);if(u===-1)throw Error('unfiltered');
 const P2=order.slice(0,i).filter(test);if(rec(P2))return true;s.remove(u)}
 return false
}
rec(Array.from({length:49},(_,i)=>i).filter(i=>!root.includes(i)&&test(i)));
return {nodes,tests,max,grads,capped,witness,stats:s.stats()}
}

const out={};for(const U of [[2,3,4,5],[2,4,5,6],[3,4,5,6]]){
 const r=extendLift(U,[0,1],15,450000);if(r.capped||r.witness)throw Error('unresolved');out[U.join('')]=r}
const C=[];for(let i=0;i<=3;i++)for(let j=0;j<=3;j++)if(j!==3||i===1||i===2)C.push([i,j]);
let hist={};for(let i=0;i<C.length;i++)for(let j=0;j<i;j++){const [x,y]=C[i],[u,v]=C[j],h=(x-u)**2+(y-v)**2;hist[h]=(hist[h]||0)+1}
if(C.length!==14||Object.keys(hist).length!==8)throw Error('lower');
console.log(JSON.stringify({upper:out,lower:{sites:C,histogram:hist}},null,2));
