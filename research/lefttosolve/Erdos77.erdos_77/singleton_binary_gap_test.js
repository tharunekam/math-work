// Exact binary-versus-singleton endpoint obstruction on noncopy Paley17.
function* comb(xs,k,i=0,a=[]){if(k===0){yield a;return}for(let j=i;j<=xs.length-k;j++)yield* comb(xs,k-1,j+1,[...a,xs[j]])}
const V=Array.from({length:17},(_,i)=>i),res=new Set(V.slice(1).map(i=>i*i%17));
const adj=(a,b)=>+res.has((a-b+17)%17);
const E=[0,4,6,7,8,9,11,13,14],U=[1,2,3,5,10,12,15,16],T=[0,1,9,8,2,11,14,13];
const W=V.filter(w=>!T.includes(w)),h=E.length,idx=Array.from({length:h},(_,i)=>i),ui=U.map((_,i)=>i);
function assert(x,s){if(!x)throw Error(s)}
assert([...comb(ui,2)].every(([i,j])=>adj(U[i],U[j])===adj(T[i],T[j])),'embedding');
assert([...comb(V,4)].every(K=>new Set([...comb(K,2)].map(([a,b])=>adj(a,b))).size===2),'avoiding graph');
const row=(x,vs)=>vs.map(u=>adj(x,u)).join('');
const old=E.map(e=>row(e,U)),neu=W.map(w=>row(w,T));const near=[];for(let i=0;i<h;i++)for(let j=0;j<h;j++)if([...old[i]].filter((c,k)=>c!==neu[j][k]).length<=1)near.push([i,j]);
const C=[[],[]];
for(let a=1;a<=2;a++)for(let b=1;b<=2;b++)if(a*b<=2)for(const D of comb(idx,a))for(const B of comb(idx,b))for(const c of [0,1]){
 if(![...comb(D,2)].every(([i,j])=>adj(E[i],E[j])===c)||![...comb(B,2)].every(([i,j])=>adj(W[i],W[j])===c))continue;
 if([...comb(ui,4-a-b)].some(S=>[...comb(S,2)].every(([i,j])=>adj(U[i],U[j])===c)&&S.every(i=>D.every(e=>adj(E[e],U[i])===c)&&B.every(w=>adj(W[w],T[i])===c))))C[c].push(D.flatMap(e=>B.map(w=>e*h+w)));
}
const units=C.map(F=>new Set(F.filter(K=>K.length===1).map(K=>K[0])));
const D=new Set([...units[0]].filter(p=>units[1].has(p)));
function matching(Q){const m=new Map();function dfs(e,S){for(let w=0;w<h;w++)if(Q.has(e*h+w)&&!S.has(w)){S.add(w);if(!m.has(w)||dfs(m.get(w),S)){m.set(w,e);return true}}return false}return idx.reduce((a,e)=>a+Number(dfs(e,new Set())),0)}
const endpoints=Array.from({length:2*h},(_,i)=>i),allPairs=Array.from({length:h*h},(_,i)=>i);
let covers=0,unitReject=0,binaryReject=0,sat=0;
function sccBad(P){const A=Array.from({length:2*h*h},()=>[]);for(let c=0;c<2;c++)for(const K of C[c])if(K.every(p=>P.has(p))){const p=K[0],q=K[K.length-1];A[2*p+c].push(2*q+1-c);A[2*q+c].push(2*p+1-c)}
function reach(a,b){const Q=[a],seen=new Set(Q);for(let i=0;i<Q.length;i++){if(Q[i]===b)return true;for(const y of A[Q[i]])if(!seen.has(y)){seen.add(y);Q.push(y)}}return false}
return [...P].some(p=>reach(2*p,2*p+1)&&reach(2*p+1,2*p));}
for(const Z of comb(endpoints,h-1)){covers++;const P=new Set(allPairs.filter(p=>!Z.includes(Math.floor(p/h))&&!Z.includes(h+p%h)));if([...D].some(p=>P.has(p))){unitReject++;continue}if(sccBad(P))binaryReject++;else sat++}
assert(covers===43758&&unitReject+binaryReject===covers&&sat===0,'all covers of size h-1 rejected');
const result={E,U,T,W,oldRows:old,newRows:neu,radiusOneMatching:matching(new Set(near.map(([i,j])=>i*h+j))),dualSingletonMatching:matching(D),dualSingletonPairs:[...D].map(p=>[Math.floor(p/h),p%h]),shortClauses:C.map(F=>F.length),covers,unitReject,binaryReject,sat,exactShortOpt:h};
assert(result.dualSingletonMatching===6,'singleton matching');
console.log(JSON.stringify(result,null,2));
