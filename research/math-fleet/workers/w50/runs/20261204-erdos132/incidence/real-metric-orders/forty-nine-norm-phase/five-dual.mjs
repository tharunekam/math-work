function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
}
function enumerateCores(B,goal){const md=x=>(x%7+7)%7,D=Array.from({length:49},(_,i)=>Array.from({length:49},(_,j)=>md((i%7-j%7)**2+(Math.floor(i/7)-Math.floor(j/7))**2))),out=[];let nodes=0;function expand(C,P){nodes++;if(C.length===goal){out.push(C.slice());return}for(let i=0;i<P.length&&C.length+P.length-i>=goal;i++){let v=P[i];expand(C.concat(v),P.slice(i+1).filter(x=>B[D[v][x]]));}}expand([0,1],Array.from({length:47},(_,i)=>i+2).filter(v=>B[D[0][v]]&&B[D[1][v]]));return {out,nodes};}
function liftSystem(U){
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
function localRigid(U,C){const S=liftSystem(U);let ops=0,conflict;function rec(start){for(let j=start;j<C.length;j++){ops++;let m=S.add(C[j]);if(m<0){conflict=S.C.concat(C[j]);return true}if(rec(j+1))return true;S.remove(m)}return false}rec(0);return {ops,conflict}}
function certFor(C){const E=[],n=C.length,cols=2*n+7,mod=x=>(x%7+7)%7,I=[0,1,4,5,2,3,6];for(let i=0;i<n;i++)for(let j=0;j<i;j++){const dx=C[i]%7-C[j]%7,dy=Math.floor(C[i]/7)-Math.floor(C[j]/7),ns=dx*dx+dy*dy,h=ns%7,q=(ns-h)/7;let a=Array(cols+1).fill(0);a[2*i]=mod(2*dx);a[2*i+1]=mod(2*dy);a[2*j]=mod(-2*dx);a[2*j+1]=mod(-2*dy);a[2*n+h]=6;a[cols]=q%7;E.push(a)}
let M=[],m=E.length;for(let i=0;i<m;i++){let a=E[i].concat(Array(m).fill(0));a[cols+1+i]=1;let p=cols-1;for(;p>=0;p--){let t=a[p];if(!t)continue;if(!M[p]){let k=I[t];M[p]=a.map(v=>mod(v*k));break}a=a.map((v,j)=>mod(v-t*M[p][j]));}
if(p<0&&a[cols]){let w=a.slice(cols+1).map(v=>mod(v*I[a[cols]]));for(let j=0;j<=cols;j++)if(mod(E.reduce((s,r,i)=>s+r[j]*w[i],0))!==Number(j===cols))throw Error('dual');return w}}
throw Error('not contradictory')}
function fiveCover(){
 const F=field7(),H=[1,3,4,5,6],B=[0,1,0,1,1,1,1],cores=enumerateCores(B,10).out,mask=C=>C.reduce((s,x)=>s|1n<<BigInt(x),0n),masks=cores.map(mask),live=Array(cores.length).fill(true),templates=[];
 const all=Array.from({length:49},(_,i)=>i),norm1=all.filter(x=>F.norm(x)===1);
 const trans=[];for(const u of norm1)for(let g=0;g<=1;g++)for(const t of all){
 let m=all.map(x=>F.sub(F.mul(u,g?F.conj(x):x),t));trans.push(m)}
 let remain=cores.length;
 for(let i=0;i<cores.length;i++){if(!live[i])continue;let T=localRigid(H,cores[i]).conflict;if(!T)throw Error('no rigid conflict');
 for(let j=T.length-1;j>=0;j--){let D=T.filter((_,k)=>k!==j),x=localRigid(H,D).conflict;if(x)T=x}
 let images=[...new Set(trans.map(z=>mask(T.map(k=>z[k]))))],hits=0;for(let j=i;j<cores.length;j++){if(live[j]&&images.some(s=>(masks[j]&s)===s)){live[j]=false;hits++}}
 if(!hits)throw Error('group');templates.push({T,w:certFor(T),images:images.length,hits});remain-=hits;
 }
 return {n:cores.length,remain,templates};
}
function independentCover(templates) {
 const H=[1,3,4,5,6],B=[0,1,0,1,1,1,1],C=enumerateCores(B,10).out,F=field7();
 const targets=new Map(),mask=T=>T.reduce((s,x)=>s|1n<<BigInt(x),0n),units=Array.from({length:48},(_,i)=>i+1).filter(z=>F.norm(z)===1);
 for(let a=0;a<templates.length;a++)for(const u of units)for(const b of [0,1])for(let t=0;t<49;t++){
  const T=templates[a].T.map(x=>F.add(t,F.mul(u,b?F.conj(x):x))),w=mask(T);
  targets.set(w,(targets.get(w)||0n)|(1n<<BigInt(a)));
 }
 const signatures=new Map();let missed=0;for(const T of C){let ids=0n;function recur(i,n,m){if(n===5||n===6)ids|=targets.get(m)||0n;if(n===6)return;for(let j=i;j<T.length;j++)recur(j+1,n+1,m|(1n<<BigInt(T[j])))}recur(0,0,0n);if(!ids)missed++;let s=ids.toString();signatures.set(s,1+(signatures.get(s)||0))}
 if(missed)throw Error('uncovered '+missed);let live=[...signatures].map(([s,m])=>[BigInt(s),m]),greedy=[];
 while(live.length){let sizes=templates.map((_,i)=>live.reduce((sum,[s,m])=>sum+(s&(1n<<BigInt(i))?m:0),0));const i=sizes.indexOf(Math.max(...sizes));greedy.push(i);live=live.filter(([s])=>!(s&(1n<<BigInt(i))))}
 return {checked:C.length,orbitEntries:targets.size,distinctSignatures:signatures.size,greedy,signatureCounts:[...signatures]};
}

function coverMinimum(sig,incumbent){
 let masks=sig.map(z=>BigInt(z[0]));const pop=a=>a.toString(2).split('1').length-1,memo=new Map();masks.sort((a,b)=>pop(a)-pop(b));let minimal=[];for (let u of masks)if(!minimal.some(v=>(u&v)===v))minimal.push(u);
 let best=incumbent.slice(),nodes=0;function visit(Q,chosen){nodes++;if(!Q.length){if(chosen.length<best.length)best=chosen.slice();return}if(chosen.length+1>=best.length)return;let vs=0n,lb=0;for(let u of Q)if(!(u&vs)){vs|=u;lb++}if(chosen.length+lb>=best.length)return;
 const p=Q[0],opts=[];for(let i=0;i<35;i++)if(p>>BigInt(i)&1n)opts.push(i);opts.sort((a,b)=>Q.filter(x=>x>>BigInt(b)&1n).length-Q.filter(x=>x>>BigInt(a)&1n).length);
 for(let i of opts)visit(Q.filter(x=>!(x>>BigInt(i)&1n)),chosen.concat(i))}
 visit(minimal,[]);return {best,nodes,minimal:minimal.map(String)};}
function certTree(templates){
 const F=field7(),H=[1,3,4,5,6],N=49,all=Array.from({length:N},(_,i)=>i),units=all.filter(z=>F.norm(z)===1),bit=v=>1n<<BigInt(v),mask=T=>T.reduce((s,x)=>s|bit(x),0n),images=[],seen=new Set;
 for(let a=0;a<templates.length;a++)for(const u of units)for(const c of [0,1])for(let t=0;t<49;t++){let m=mask(templates[a].T.map(z=>F.add(t,F.mul(u,c?F.conj(z):z))));if(!seen.has(m)){seen.add(m);images.push({m,a,u,c,t})}}
 const idx=all.map(v=>images.filter(z=>z.m&bit(v)));const D=all.map(i=>all.map(j=>H.includes(F.norm(F.sub(i,j)))));let total=0,leaves=0,bounds=0,selections=[],fifo=0,undetected=[];
 function rec(C,P,refs){total++;if(C.length+P.length<10){bounds++;return 0}const M=mask(C),m=refs.find(x=>(x.m&M)===x.m);if(m){leaves++;const key=[m.a,m.u,m.c,m.t];selections.push(key);return key}if(C.length>=10){undetected.push(C);return -1}
 let v=P[0],rest=P.slice(1),next=rest.filter(x=>D[v][x]);return [rec(C.concat(v),next,idx[v]),rec(C,rest,[])];}
 const tree=rec([0,1],all.filter(v=>v>1&&D[0][v]&&D[1][v]),idx[1]);return {total,leaves,bounds,undetected,tree,selectors:selections.length};
}
const cover=fiveCover(),ind=independentCover(cover.templates),m=coverMinimum(ind.signatureCounts,ind.greedy),templates=m.best.map(i=>cover.templates[i]),tr=certTree(templates);
if(tr.undetected.length)throw Error('incomplete');
const compact={candidates:cover.n,templates,independent:{covered:ind.checked,signatures:ind.distinctSignatures,minimalConstraints:m.minimal.length},decision:{nodes:tr.total,blocked:tr.leaves,cardinalityBounds:tr.bounds,uncovered:tr.undetected.length}};
console.log(JSON.stringify(compact,null,2));
