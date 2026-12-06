// Independent direct triple-span replay; see SCORE-FOUR-FRAME.md for the pinned surviving matrix.
function hostAudit(){
const assert=(x,m)=>{if(!x)throw Error(m)};
const G=`100000011222121 010000011122212 001000012112221 000100011211222 000010012121122 000001012212112 000000112221211`.split(" ").map(r=>[...r].map(Number));
const tuples=n=>Array.from({length:3**n},(_,i)=>Array.from({length:n},(_,j)=>Math.floor(i/3**(n-1-j))%3));
const norm=v=>{let a=v.map(x=>((x%3)+3)%3),f=a.find(x=>x);return f?a.map(x=>x*f%3).join(""):null};
const plus=(a,b,k)=>norm(a.map((x,i)=>x+k*b[i]));
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)%3;
const P=tuples(7).filter(v=>v.find(x=>x)===1);
const R=Array.from({length:15},(_,j)=>[...norm(G.map(r=>r[j]))].map(Number)).sort((a,b)=>a.join("").localeCompare(b.join("")));
const Rs=new Set(R.map(v=>v.join(""))), E=new Map();
for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let k=1;k<=2;k++){const p=plus(R[a],R[b],k);assert(!E.has(p),"RR secants distinct");E.set(p,`${a},${b}`);}
const H=P.filter(v=>R.every(r=>dot(v,r)!==0));
const X=P.filter(v=>!Rs.has(v.join(""))&&!E.has(v.join(""))&&H.filter(h=>dot(h,v)===0).length===4);
assert(X.length===168,"candidate domain");
const keys=X.map(v=>v.join("")), ix=new Map(keys.map((k,i)=>[k,i]));
const sec=X.map((v,i)=>X.map((w,j)=>i===j?[]:[plus(v,w,1),plus(v,w,2)]));
const bad=sec.map(row=>row.map(s=>s.some(p=>Rs.has(p))));
const hist={}, mixed={}, pairMultiplicity={}, fourHostCounts={};let nq=0,nm=0;
const plane=(a,b,c)=>new Set(tuples(3).map(t=>norm(a.map((x,i)=>t[0]*x+t[1]*b[i]+t[2]*c[i]))).filter(x=>x!==null));
function bump(obj,k){obj[k]=(obj[k]||0)+1;}
for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++){
 if(bad[i][j])continue;
 const count=sec[i][j].filter(p=>E.has(p)).length;
 bump(pairMultiplicity,count);
}
for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let i=0;i<X.length;i++){
 for(let s=1;s<=2;s++)for(let t=1;t<=2;t++){
  const d=norm(R[a].map((v,k)=>v+s*R[b][k]+t*X[i][k])),j=ix.get(d);
  if(j===undefined||j<=i||bad[i][j])continue;
  const U=plane(R[a],R[b],X[i]);assert(U.size===13&&[...U].filter(p=>Rs.has(p)).length===2,"mixed plane");
  const missing=new Set([...U].filter(p=>E.has(p)).map(p=>E.get(p)));assert(missing.delete(`${a},${b}`),"own pair present");
  bump(mixed,missing.size);nm++;
 }
}
for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++){
 if(bad[i][j])continue;
 for(let k=j+1;k<X.length;k++){
  if(bad[i][k]||bad[j][k]||sec[i][j].includes(keys[k]))continue;
  for(let s=1;s<=2;s++)for(let t=1;t<=2;t++){
   const d=norm(X[i].map((v,h)=>v+s*X[j][h]+t*X[k][h])),l=ix.get(d);
   if(l===undefined||l<=k||bad[i][l]||bad[j][l]||bad[k][l])continue;
   const Q=[i,j,k,l];if(H.some(h=>Q.every(a=>dot(h,X[a])===0)))continue;
   const U=plane(X[i],X[j],X[k]);assert(U.size===13&&Q.every(a=>U.has(keys[a]))&&[...U].every(p=>!Rs.has(p)),"pure plane");
   const miss=new Set([...U].filter(p=>E.has(p)).map(p=>E.get(p)));
   const labs=Q.flatMap(a=>R.map((_,b)=>[a,b]));
   const adj=labs.map(()=>new Set()), incidence=new Map();
   for(let a=0;a<labs.length;a++){const [u,v]=labs[a];for(let s=1;s<=2;s++){const p=plus(X[u],R[v],s);let z=incidence.get(p)||[];z.push(a);incidence.set(p,z);}}
   for(const z of incidence.values())for(let a=0;a<z.length;a++)for(let b=a+1;b<z.length;b++){if(labs[z[a]][0]===labs[z[b]][0])continue;adj[z[a]].add(z[b]);adj[z[b]].add(z[a]);}
   const seen=new Set();let cover=0;
   function vc(S){
    if(!S.length)return 0;
    let v=S[0],N=[];
    for(const a of S){const n=S.filter(b=>adj[a].has(b));if(n.length>N.length){v=a;N=n;}}
    if(!N.length)return 0;
    return Math.min(1+vc(S.filter(a=>a!==v)),N.length+vc(S.filter(a=>a!==v&&!N.includes(a))));
   }
   for(let a=0;a<labs.length;a++){
    if(seen.has(a))continue;let S=[a];seen.add(a);
    for(let p=0;p<S.length;p++)for(const b of adj[S[p]])if(!seen.has(b)){seen.add(b);S.push(b);}
    cover+=vc(S);
   }
   bump(hist,`${miss.size},${cover}`);nq++;
  }
 }
}
assert(nq===5208&&nm===7392,"host counts");
return {positiveNonresidue:nq,mixed:nm,mixedMissingRR:mixed,nonresidueMissingRRCross:hist,pairMultiplicity};
}
console.log(JSON.stringify(hostAudit(),null,2));
