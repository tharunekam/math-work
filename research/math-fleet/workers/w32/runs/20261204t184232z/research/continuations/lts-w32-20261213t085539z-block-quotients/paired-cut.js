function experiment(){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], add=([a,b],[c,d])=>[a+c,b+d], sub=([a,b],[c,d])=>[a-c,b-d], conj=([a,b])=>[a,-b], norm=([a,b])=>a*a+b*b;
 const Z=[0n,0n], I=[1n,0n], gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
 const alphabets={full:[[0,0],[1,0],[0,1],[1,1],[-1,0]],redundant:[[0,0],[1,0],[0,1],[2,-1],[2,1]],overfull:[[0,0],[1,0],[-1,0],[0,1],[0,-1],[2,-1],[2,1]],triangle:[[0,0],[1,0],[0,1]]};
 const big= [[2,1],[3,2],[4,1],[10,1],[10,3],[8,7]];
 const cases=[];
 for(const name of ["full","redundant"])for(const k of [2,3,4])cases.push({name,slots:Array.from({length:k+1},(_,i)=>i),factors:[[2,1]]});
 for(const k of [2,3])cases.push({name:"overfull",slots:Array.from({length:k+1},(_,i)=>i),factors:[[2,1]]});
 for(const name of ["redundant","full","triangle"])for(const slots of [[0,2,4,6],[0,1,4,9],[0,4,12,28]])cases.push({name,slots,factors:[[2,1]]});
 for(const name of ["redundant","overfull"])cases.push({name,slots:[0,1,2,3],factors:big});
 cases.push({name:"redundant",slots:[0,1,2,3],factors:[[3,2]]});
 function build(c){
  const C=alphabets[c.name].map(x=>x.map(BigInt)), g=c.factors.map(x=>x.map(BigInt)).reduce(mul,I), h=conj(g), P=norm(g), D=c.slots.at(-1), gp=[I],hp=[I];
  for(let j=1;j<=D;j++){gp.push(mul(gp.at(-1),g));hp.push(mul(hp.at(-1),h))}
  const free=c.slots.slice(0,-1), weights=free.map(j=>mul(gp[j],hp[D-j])), T=gp[D], U=[], W=[], seen=new Set(), parity=[];
  const rec=(j,x,w,p)=>{if(j===free.length){const k=String(x);if(!seen.has(k)){seen.add(k);U.push(x);W.push(w);parity.push(p)}return}for(let t=0;t<C.length;t++)rec(j+1,add(x,mul(C[t],weights[j])),w.concat(t),p^(t!==0?1:0))};
  rec(0,Z,[],0);
  return {C,g,h,P,D,T,U,W,parity,raw:C.length**free.length};
 }
 function direct(b,s,primes,checkVal){
  const A=b.U.map((u,i)=>s[i]?add(u,b.T):u), B=b.U.map((u,i)=>s[i]?u:add(u,b.T));
  const n=A.length;if(new Set(A.concat(B).map(String)).size!==2*n)throw Error("endpoints overlap");
  let K=new Set(),cols=Array.from({length:n},()=>new Map()),maxA=0,maxB=0,minA=n,minB=n,gg=0n,R2=0n,primeChecks=0,unitChecks=0,extras=0,spanSet=new Set();
  for(const x of A.concat(B)){let z=norm(x);if(z>R2)R2=z}
  for(let i=0;i<n;i++){let row=new Map();for(let j=0;j<n;j++){
   let L=norm(sub(A[i],B[j]));if(!L)throw Error("zero");K.add(L);row.set(L,(row.get(L)||0)+1);cols[j].set(L,(cols[j].get(L)||0)+1);
   if(checkVal){
    const ds=b.W[i].map((x,k)=>sub(b.C[x],b.C[b.W[j][k]])).concat([[BigInt(s[i]+s[j]-1),0n]]);
    let f=0,l=ds.length-1;while(!norm(ds[f]))f++;while(!norm(ds[l]))l--;
    const span=checkVal[l]-checkVal[f];spanSet.add(span);
    for(const p of primes){let z=L,v=0;while(z%p===0n){z/=p;v++}let lower=b.D-span;if(v<lower)throw Error("valuation lower");primeChecks++;if(norm(ds[f])%p&&norm(ds[l])%p){unitChecks++;if(v!==lower)throw Error("exact span")}if(v>lower)extras++}
   }
  }maxA=Math.max(maxA,...row.values());minA=Math.min(minA,row.size)}
  for(const row of cols){maxB=Math.max(maxB,...row.values());minB=Math.min(minB,row.size)}
  for(const L of K)gg=gcd(gg,L);
  return {K:K.size,edges:n*n,maxA,maxB,minA,minB,gcd:String(gg),R2:String(R2),subperiod:R2<b.P**BigInt(2*b.D),primeChecks,unitChecks,extras,spanCount:spanSet.size};
 }
 function disk(n){let R=Math.ceil(Math.sqrt(n))+3, p=[[],[]];for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)p[(x+y+2*R)%2].push([x,y]);for(const c of p)c.sort((a,b)=>a[0]**2+a[1]**2-b[0]**2-b[1]**2||a[0]-b[0]||a[1]-b[1]);let A=p[0].slice(0,n),B=p[1].slice(0,n),K=new Set(),R2=0;for(const a of A.concat(B))R2=Math.max(R2,a[0]**2+a[1]**2);for(const a of A)for(const b of B)K.add((a[0]-b[0])**2+(a[1]-b[1])**2);return {K:K.size,R2,edges:n*n}}
 function optimize(b){
  const n=b.U.length,ids=new Map(),labels=[],constraints=[],edges=[],adj=Array.from({length:n},()=>[]);
  function id(L){if(!ids.has(L)){ids.set(L,labels.length);labels.push(L);constraints.push([])}return ids.get(L)}
  const anchor=id(norm(b.T));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   const v=sub(b.U[i],b.U[j]),l0=id(norm(v)),l1=id(norm(add(v,b.T))),l2=id(norm(sub(v,b.T)));
   const e={i,j,a:[l0],b:l1===l2?[l1]:[l1,l2]};edges.push(e);adj[i].push(e);adj[j].push(e);
   const x=(i*n+j)*2;constraints[l0].push(x);constraints[l1].push(x+1);if(l1!==l2)constraints[l2].push(x+1);
  }
  const parent=new Int32Array(n), xr=new Int8Array(n),rank=new Uint8Array(n),stamp=new Int32Array(n);let conflicts=0,unavoidable=1,first=null;
  function root(i){if(parent[i]===i)return [i,0];let [r,x]=root(parent[i]);xr[i]^=x;parent[i]=r;return [r,xr[i]]}
  for(let l=0;l<labels.length;l++){
   if(l===anchor||constraints[l].length<2)continue;let bad=false;
   for(const code of constraints[l]){let w=Math.floor(code/2),i=Math.floor(w/n),j=w%n,r=code%2;for(const u of [i,j])if(stamp[u]!==l+1){stamp[u]=l+1;parent[u]=u;xr[u]=0;rank[u]=0}
    let [a,x]=root(i),[b0,y]=root(j);if(a===b0){if((x^y)!==r){bad=true;break}}else{if(rank[a]<rank[b0]){[a,b0]=[b0,a];[x,y]=[y,x]}parent[b0]=a;xr[b0]=x^y^r;if(rank[a]===rank[b0])rank[a]++}
   }if(bad){conflicts++;unavoidable++;if(first===null)first={label:String(labels[l]),constraints:constraints[l].slice(0,50)}}
  }
  let seed=123456789;const rnd=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
  const init=b.parity.map(x=>x^b.parity[0]);let best=null,starts=[];
  function run(s,search){s=s.map(x=>x^s[0]);let count=new Int32Array(labels.length),K=0,flips=0;
   function change(l,d){if(count[l]===0&&d>0)K++;count[l]+=d;if(count[l]===0&&d<0)K--;if(count[l]<0)throw Error("negative count")}
   change(anchor,1);for(const e of edges)for(const l of (s[e.i]===s[e.j]?e.b:e.a))change(l,1);
   const initial=K;
   function flip(i){for(const e of adj[i]){let same=s[e.i]===s[e.j];for(const l of (same?e.b:e.a))change(l,-1);for(const l of (same?e.a:e.b))change(l,1)}s[i]^=1}
   if(search)for(let pass=0;pass<8;pass++){let order=Array.from({length:n-1},(_,i)=>i+1);for(let i=order.length-1;i>0;i--){let j=rnd()%(i+1);[order[i],order[j]]=[order[j],order[i]]}let accepted=0;for(const i of order){let old=K;flip(i);if(K<old){accepted++;flips++}else flip(i)}if(!accepted)break}
   starts.push({initial,K,flips});if(best===null||K<best.K)best={K,s:s.slice()};
   return initial;
  }
  const parityK=run(init,true);run(Array(n).fill(0),true);for(let r=0;r<3;r++)run(Array.from({length:n},()=>rnd()%2),true);
  if(best.K<unavoidable)throw Error("unavoidable violation");
  return {parityK,optimizedK:best.K,signs:best.s.join(""),unavoidable,conflicts,first,universe:labels.length,starts};
 }
 let results=[];for(const c of cases){let b=build(c),opt=optimize(b),s=opt.signs.split("").map(Number),primes=c.factors.map(x=>BigInt(x[0]**2+x[1]**2));let raw=direct(b,b.parity,[],null),best=direct(b,s,primes,c.slots),control=disk(b.U.length);
  if(raw.K!==opt.parityK||best.K!==opt.optimizedK)throw Error("cut replay mismatch");if(best.gcd!=="1")throw Error("nonprimitive");
  results.push({...c,n:b.U.length,rawWords:b.raw,P:String(b.P),g:b.g.map(String),alphabet:alphabets[c.name],...opt,parity:raw,optimized:best,disk:control})
 }
 return {kind:"research-only",results};
}
console.log(JSON.stringify(experiment(),null,2));
