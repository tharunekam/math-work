// Run with node. Independent finite checks; no asymptotic claim.
function audit(){
const out={families:0,minimalCovers:0,rankChecks:0,relativeDeletionChecks:0,conditionalFiberChecks:0,pairSelectors:0,pairVectorChecks:0,traceFamilies:0,minimalTraceCovers:0,traceDeletionChecks:0,strictExample:null};
const range=n=>Array.from({length:n},(_,i)=>i);
function dot(a,b){let x=a&b,p=0;while(x){p^=1;x&=x-1}return p}
function span(rows){let s=new Set([0]);for(const v of rows){if(s.has(v))continue;for(const x of Array.from(s))s.add(x^v)}return [...s]}
function rank(rows){let b=new Map;for(let x of rows){while(x){let p=31-Math.clz32(x);if(b.has(p))x^=b.get(p);else{b.set(p,x);break}}}let r=b.size;if(span(rows).length!==2**r)throw Error("independent rank disagreement");out.rankChecks++;return r}
function vanish(C,f){return C.every(x=>dot(x,f)===0)}
function subspaces(d){let seen=new Map([["0",[0]]]);for(const S of seen.values())for(let x=1;x<2**d;x++)if(!S.includes(x)){let T=[...S,...S.map(y=>y^x)].sort((a,b)=>a-b);seen.set(T.join(","),T)}return [...seen.values()]}
function examine(F,d,allSelectors){
 const D=range(2**d),m=F.length,all=range(m);out.families++;
 const A=F.map(C=>D.filter(f=>vanish(C,f))),hits=D.map(f=>all.filter(i=>A[i].includes(f))),covers=hits.every(h=>h.length>0);
 const priv=all.map(i=>D.filter(f=>hits[f].length===1&&hits[f][0]===i)),minimal=covers&&priv.every(p=>p.length>0);
 if(minimal)out.minimalCovers++;
 const r=rank(F.flat());
 // Exhaust all deletion sets on small or minimal families; larger nonminimal samples use singleton and complete deletions.
 const masks=m<=6||minimal?range(2**m).slice(1):[...all.map(i=>1<<i),(1<<m)-1];
 for(const mask of masks){
   const J=all.filter(i=>mask>>i&1),K=all.filter(i=>!(mask>>i&1)),B=span(K.flatMap(i=>F[i])),br=rank(B);
   if(minimal&&r-br>J.length-1)throw Error("essential rank inequality");
   const ds=J.map(i=>rank([...B,...F[i]])-br);
   const sum=ds.reduce((a,x)=>a+2**(-x),0);
   const good=D.filter(f=>K.every(i=>!A[i].includes(f)));
   if(sum<1 && covers!==(good.length===0))throw Error("relative deletion");
   out.relativeDeletionChecks++;
   // Independent direct enumeration of affine fibers; sample representatives to control work.
   if(good.length&& (minimal||m<=4||mask===(1<<m)-1)){
     for(const f0 of allSelectors?good:good.slice(0,2)){
       const fiber=D.filter(f=>vanish(B,f^f0));let total=0;
       for(let j=0;j<J.length;j++){
         const C=F[J[j]],compatible=C.filter(x=>B.includes(x)).every(x=>dot(x,f0)===0);
         const n=fiber.filter(f=>vanish(C,f)).length;
         if(n!==(compatible?fiber.length/2**ds[j]:0))throw Error("fiber count");
         total+=n;
       }
       if(covers&&total<fiber.length)throw Error("conditional bound");
       out.conditionalFiberChecks++;
     }
   }
 }
 if(!covers)return;
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)if(priv[i].length&&priv[j].length){
  for(const f of allSelectors?priv[i]:priv[i].slice(0,2))for(const g of allSelectors?priv[j]:priv[j].slice(0,2)){
   const opts=all.filter(k=>k!==i&&k!==j).map(k=>F[k].filter(x=>dot(x,f)&&dot(x,g)));
   if(opts.some(x=>!x.length))throw Error("simultaneous selector");
   function visit(v){if(v.length<opts.length){for(const x of allSelectors?opts[v.length]:opts[v.length].slice(0,2))visit([...v,x]);return}
     out.pairSelectors++;
     const T=span(v),X=F[i].filter(x=>dot(x,g)),Y=F[j].filter(y=>dot(y,f));
     for(const x of X)for(const y of Y){
       if(T.includes(x)||T.includes(y)||!T.includes(x^y)||!dot(x^y,f))throw Error("pair difference");
       const U=span([...v,x]);if(![...F[i],...F[j]].every(w=>U.includes(w)))throw Error("pair span");
       out.pairVectorChecks++;
     }
   }visit([]);
  }
 }
}
for(let d=1;d<=3;d++){const S=subspaces(d).filter(C=>C.length>1);for(let m=0;m<2**S.length;m++)examine(S.filter((_,i)=>m>>i&1),d,true)}
let seed=314159265;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
for(let d=4;d<=6;d++)for(let trial=0;trial<300;trial++){let F=[];for(let i=0,n=1+rnd(7);i<n;i++){let C=span(range(1+rnd(d)).map(()=>1+rnd(2**d-1))).sort((a,b)=>a-b);if(!F.some(A=>A.join(",")===C.join(",")))F.push(C)}examine(F,d,false)}
const F=[1,2,4,8,3].map(n=>range(16).filter(x=>!dot(n,x))).concat([1,2,4].map(n=>range(8).filter(x=>!dot(n,x)).map(x=>x<<4)));
examine(F,7,false);const safe=range(128).filter(f=>F.every(C=>!vanish(C,f)));if(!safe.length||rank(F.slice(0,5).flat())!==4)throw Error("strict example");out.strictExample={safeSignings:safe.length,globalSum:11/8,relativeSums:[5/8,3/4]};
for(let n=1;n<=4;n++){
 const labels=range(2**n).slice(1);const traces=labels.map(t=>range(n).filter(i=>t>>i&1));
 for(let mask=1;mask<2**labels.length;mask++){
  const F=traces.filter((_,i)=>mask>>i&1),U=[...new Set(F.flat())],m=F.length;out.traceFamilies++;
  const hits=range(2**n).map(f=>F.map((T,i)=>T.every(x=>((f>>x)&1)===((f>>T[0])&1))?i:-1).filter(i=>i>=0));
  if(!hits.every(h=>h.length)||!range(m).every(i=>hits.some(h=>h.length===1&&h[0]===i)))continue;
  out.minimalTraceCovers++;
  for(let z=1;z<2**m;z++){let K=F.filter((_,i)=>!(z>>i&1)),parent=range(n);const root=x=>{while(parent[x]!==x)x=parent[x];return x};for(const T of K)for(const x of T)parent[root(x)]=root(T[0]);let c=new Set(U.map(root)).size;let j=range(m).filter(i=>z>>i&1).length;if(c>j)throw Error("trace component bound");out.traceDeletionChecks++}
 }
}
return out
}
console.log(JSON.stringify(audit(), null, 2));
