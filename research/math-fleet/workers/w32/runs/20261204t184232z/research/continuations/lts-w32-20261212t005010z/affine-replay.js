function main(){
  const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b){[a,b]=[b,a%b]}return a};
  const lcm=(a,b)=>a/gcd(a,b)*b;
  const prime=n=>{if(n<2||n%2===0)return n===2;for(let k=3;k*k<=n;k+=2)if(n%k===0)return false;return true};
  const dot=[1,0,-1,0],vec=[[1,0],[0,1],[-1,0],[0,-1]];
  const lex=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0};
  const word=(n,g)=>Array.from({length:g},(_,i)=>(n>>(2*i))&3);
  function census(h){
    const g=h.length,L=h.reduce((acc,a)=>h.reduce((u,b)=>a===b?u:lcm(u,Math.abs(a-b)),acc),1);
    if(!Number.isSafeInteger(L)||!Number.isSafeInteger(L*g))throw Error("unsafe");
    const M=h.map(a=>h.map(b=>a===b?0:L/(b-a))),seen=new Map();
    let grams=0;
    for(let n=0;n<4**(g-1);n++){
      const d=[0,...word(n,g-1)],r=d.map(x=>(4-x)%4);
      if(lex(d,r)>0)continue;
      const k=M.map((row,i)=>row.reduce((s,c,j)=>s+c*dot[(d[i]-d[j]+4)%4],0)).join(",");
      if(!seen.has(k))seen.set(k,[]);
      seen.get(k).push(d);grams++;
    }
    const exceptional=[...seen.entries()].filter(([,a])=>a.length>1).map(([signature,words])=>({signature,words}));
    return {offsets:h,L,gram:grams,symbolic:seen.size,exceptional};
  }
  function primesFor(h){
    const t=4*[3,5,7,11].reduce((v,p)=>new Set(h.map(x=>x%p)).size===p?v*p:v,1);
    for(let q=5;q<1000000;q+=4){const p=h.map(i=>q+t*i);if(p.every(prime))return {q,t,p}}
    return null;
  }
  function actual(p, selected=null){
    const g=p.length,n=2**g,Q=p.reduce((a,b)=>a*BigInt(b),1n),w=p.map(x=>Q/BigInt(x));
    let table=Array.from({length:g},(_,i)=>{let tab=[];for(let a=0;a<2;a++)for(let b=0;b<2;b++){let x=a-b,y=(a^(i%2))-(b^(i%2)^1),d=vec.findIndex(v=>v[0]===x&&v[1]===y);tab[d]=[a,b]}return tab});
    const D=new Set(),pins=Array.from({length:n},()=>new Set()),words=Array.from({length:n},()=>new Set());
    let edges=0;
    for(let i=0;i<4**g;i++){
      let d=word(i,g),x=0n,y=0n,a=0,b=0;
      for(let j=0;j<g;j++){x+=w[j]*BigInt(vec[d[j]][0]);y+=w[j]*BigInt(vec[d[j]][1]);a+=table[j][d[j]][0]*2**j;b+=table[j][d[j]][1]*2**j}
      if(selected&&(!selected[0].has(a)||!selected[1].has(b)))continue;
      let k=x*x+y*y;D.add(k);pins[a].add(k);words[a].add(b);edges++;
      for(let j=0;j<g;j++)if((k-w[j]*w[j])%BigInt(p[j])!==0n)throw Error("residue");
    }
    const size=selected?selected[0].size:n,vals=pins.filter(s=>s.size).map(s=>s.size);
    if(edges!==size*size||words.filter(s=>s.size).length!==size||words.some(s=>s.size!==0&&s.size!==size))throw Error("edge completeness");
    const gg=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
    const spectrumGcd=[...D].reduce(gg,0n).toString();
    return {p,n:size,K:D.size,pinMin:Math.min(...vals),pinMax:Math.max(...vals),edges,spectrumGcd};
  }
  const regular=[];for(const h of [...Array.from({length:6},(_,i)=>Array.from({length:i+3},(_,j)=>j)),[0,1,2,10,11,12],[0,1,2,100,101,102],[0,1,2,10,11,12,20,21,22]]){
    const c=census(h),par=primesFor(h);regular.push({...c,...(par?{actual:actual(par.p)}:{})});
  }
  const search=[];
  function* comb(lo,hi,k,prefix=[]){if(k===0){yield prefix;return}for(let i=lo;i<=hi-k+1;i++)yield*comb(i+1,hi,k-1,[...prefix,i])}
  for(const [g,endmax] of [[5,16],[6,12],[7,10]]){
    const hist={},best=[];let mx=-1,count=0,classes=0;
    for(let last=g-1;last<=endmax;last++)for(const interior of comb(1,last-1,g-2)){
      const h=[0,...interior,last];
      if(h.reduce(gcd,0)!==1||lex(h,[...h].reverse().map(x=>last-x))>0)continue;
      const c=census(h),saving=c.gram-c.symbolic;count++;classes+=c.gram;hist[saving]=(hist[saving]||0)+1;
      if(saving>mx){best.length=0;mx=saving}
      if(saving===mx)best.push(c);
    }
    for(const c of best.slice(0,4)){const par=primesFor(c.offsets);if(par)c.actual=actual(par.p)}
    search.push({g,endmax,count,classes,hist,best:best.slice(0,4)});
  }
  // Matched-word sparse comparisons with one prime perturbed, not matched radii.
  let seed=193;function random(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
  function mask(n,k){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>=n-k;i--){let j=random(i+1);[a[i],a[j]]=[a[j],a[i]]}return new Set(a.slice(n-k))}
  const sparse=[];
  const p=search[0].best[0].actual.p,control=[...p];let pp=p.at(-1)+4;while(!prime(pp)||p.includes(pp))pp+=4;control[control.length-1]=pp;
  // Precompute complete tables for fast exact subset comparisons.
  function table(ps){
    const g=ps.length,n=2**g,Q=ps.reduce((a,b)=>a*BigInt(b),1n),w=ps.map(x=>Q/BigInt(x));
    function pts(col){return Array.from({length:n},(_,i)=>{let x=0n,y=0n;for(let j=0;j<g;j++){let a=(i>>j)&1;x+=BigInt(a)*w[j];y+=BigInt(a^(j%2)^col)*w[j]}return [x,y]})}
    const A=pts(0),B=pts(1);return A.map(([x,y])=>B.map(([u,v])=>(x-u)**2n+(y-v)**2n));
  }
  let d=table(p),c=table(control);
  for(const n of [8,16,24]){
    let best=null;
    for(let iter=0;iter<1000;iter++){
      let A=mask(32,n),B=mask(32,n),k=new Set(),l=new Set();for(let i of A)for(let j of B){k.add(d[i][j]);l.add(c[i][j])}
      const entry={n,K:k.size,controlK:l.size,saving:l.size-k.size,A:[...A].sort((a,b)=>a-b),B:[...B].sort((a,b)=>a-b)};
      if(!best||entry.saving>best.saving||entry.saving===best.saving&&entry.K<best.K)best=entry;
    }
    const sel=[new Set(best.A),new Set(best.B)],a=actual(p,sel),b=actual(control,sel);
    if(a.K!==best.K||b.K!==best.controlK)throw Error("independent Cartesian replay");
    sparse.push({...best,actual:a,control:b});
  }
  return {regular,search,sparse};
}
console.log(JSON.stringify(main(),null,2));
