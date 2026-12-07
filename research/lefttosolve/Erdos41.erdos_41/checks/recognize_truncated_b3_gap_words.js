"use strict";
function demand(v,why){if(!v)throw Error(why);}
const cmp=(a,b)=>a<b?-1:a>b?1:0;
function triples(items,signature){
  const seen=new Set();
  for(let i=0;i<items.length;i++)for(let j=i;j<items.length;j++)for(let k=j;k<items.length;k++){
    const key=signature(items[i],items[j],items[k]);if(seen.has(key))return false;
    seen.add(key);
  }
  return true;
}
function parse(W,T){
  const all=new Set(W);if(W.some(x=>x<1n||x>T)||all.size!==W.length)throw Error("invalid word");
  const P=W.filter(x=>!W.some(y=>y<x&&all.has(x-y)));
  const adj=new Map(P.map(x=>[x,P.filter(y=>x!==y&&all.has(x+y))]));
  if(P.some(x=>adj.get(x).length>2))return {why:"branch"};
  const seen=new Set(),F=[];
  for(const x of P)if(!seen.has(x)&&adj.get(x).length<=1){
    let u=x;const v=[0n];
    while(u!==undefined){
      seen.add(u);v.push(v[v.length-1]+u);u=adj.get(u).find(z=>!seen.has(z));
    }
    F.push(v);
  }
  if(seen.size!==P.length)return {why:"cycle"};
  const got=new Set();
  for(const v of F)for(const a of v)for(const b of v)if(a>b&&a-b<=T)got.add(a-b);
  if(got.size!==all.size||W.some(w=>!got.has(w)))return {why:"word"};
  const records=F.flatMap((v,i)=>v.map(x=>({x,j:i})));
  if(!triples(records,(a,b,c)=>[a.j,b.j,c.j,a.x+b.x+c.x].join("/")))return {why:"triple"};
  return {F};
}
function tags(m){
  let p=5;while(p<m||Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(i=>p%i===0))p++;
  let P=BigInt(p),B=4n*P;
  return Array.from({length:m},(_,i)=>{const x=BigInt(i);return B*B*x+B*(x*x%P)+(x*x*x%P);});
}
function realize(F,T){
  if(!F.length)return [0n];
  const max=F.flat().reduce((a,b)=>a>b?a:b),M=3n*max+T+1n,marks=tags(F.length);
  return F.flatMap((v,i)=>v.map(x=>M*marks[i]+x));
}
function word(row,T){
  const S=new Set();for(const x of row)for(const y of row)if(x>y&&x-y<=T)S.add(x-y);
  return [...S].sort(cmp);
}
function fingerprint(w){return w.reduce((v,x)=>v|(1<<(Number(x)-1)),0);}
function census(T){
  const U=BigInt(T),words=new Set(),rejections={},sample={};
  for(let mask=0;mask<1<<T;mask++){
    const W=Array.from({length:T},(_,i)=>BigInt(i+1)).filter(x=>(mask&(1<<(Number(x)-1)))!==0);
    const p=parse(W,U);
    if(p.why){rejections[p.why]=(rejections[p.why]||0)+1;if(sample[p.why]===undefined)sample[p.why]=W.map(Number);continue;}
    const A=realize(p.F,U);demand(triples(A,(a,b,c)=>a+b+c)&&fingerprint(word(A,U))===mask,"returned witness");
    words.add(mask);
  }
  return {words,rejections,sample};
}
function independent(T){
  const found=new Set(),U=BigInt(T);
  function visit(pieces,used){
    const A=realize(pieces,U);
    if(triples(A,(a,b,c)=>a+b+c))found.add(fingerprint(word(A,U)));
    // Once this physical test fails, the local equal-count collision survives all extensions.
    else return;
    for(let j=1;j<=T;j++)if(!(used&(1<<(j-1)))){
      const next=used|(1<<(j-1)),d=BigInt(j);
      if(pieces.length){
        const p=pieces.slice(),q=p[p.length-1];p[p.length-1]=[...q,q[q.length-1]+d];visit(p,next);
      }
      visit([...pieces,[0n,d]],next);
    }
  }
  visit([],0);return found;
}
function profiles(row,hs,ns){
  const seen=new Set([0]),points=new Set();
  for(const x of row)for(const r of hs){points.add(x-r);points.add(x+r+1n);}
  for(const y of points){let m=0;hs.forEach((h,i)=>{if(row.filter(x=>x>=y-h&&x<=y+h).length>=ns[i])m|=1<<i;});seen.add(m);}
  return [...seen].sort((a,b)=>a-b).join("/");
}
function genuineSamples(){
  let rows=0,games=0,cuts=0;
  const configs=[[[1n,2n],[2,2]],[[1n,2n,3n],[2,2,3]],[[2n,4n,6n],[2,3,3]]];
  function extend(A,start){
    rows++;
    for(const [hs,ns] of configs){
      const T=2n*hs[hs.length-1],r=parse(word(A,T),T);
      demand(!r.why,"rejects true input");
      const observed=profiles(A,hs,ns),combined=new Set([0]);
      for(const p of r.F)for(const code of profiles(p,hs,ns).split("/"))combined.add(Number(code));
      demand([...combined].sort((a,b)=>a-b).join("/")===observed,"profile at exact native cutoff");games++;
      for(let i=1;i+1<A.length;i++)if(A[i]-A[i-1]<=T&&A[i+1]-A[i]<=T&&A[i+1]-A[i-1]>T)cuts++;
    }
    for(let i=start;i<=23;i++){const p=[...A,BigInt(i)];if(triples(p,(a,b,c)=>a+b+c))extend(p,i+1);}
  }
  extend([],0);return {rows,games,boundaryCuts:cuts};
}
function run(){
  const cs=[];
  for(let t=1;t<=14;t++){
    const z=census(t);
    if(t<=6){const f=independent(t);demand(z.words.size===f.size&&[...f].every(w=>z.words.has(w)),"independent ordering census");}
    cs.push({T:t,accepted:z.words.size,rejected:z.rejections,examples:t===14?z.sample:undefined});
  }
  return {census:cs,genuine:genuineSamples()};
}
console.log(JSON.stringify(run(),null,2));
