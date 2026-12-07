"use strict";
// Eisenstein cube-class conditions at split primes of the reduced denominator.

const GAP=[721n,35929n,35208n];
const COVERS=[
  {name:"first",g:3,delta:[[9,-2],[33,-2],[11,-3]]},
  {name:"second",g:2,delta:[[16,-15],[34,-15],[17,-8]]},
  {name:"infinity",g:1,delta:[[1,-1],[1,-1],[1,-1]]}
];
const NAMES=["same","XY","XZ","YZ","distinct"];
const mod=(x,m)=>(x%m+m)%m;
function power(a,n,p){
  let v=1n; a=mod(a,p);
  while(n>0n){if(n%2n)v=v*a%p;a=a*a%p;n/=2n}
  return v;
}
function unitAtPrime(n,p){
  if(n===0n)throw Error("zero input");
  let v=0;while(n%p===0n){n/=p;v++}
  return [v,mod(n,p)];
}
function splitLocal(prime){
  const p=BigInt(prime);
  if(p<7n||p%3n!==1n)throw Error("expected split prime");
  let t=1n;for(let a=2n;t===1n;a++)t=power(a,(p-1n)/3n,p);
  const roots=[1n,t,t*t%p], memo=new Map();
  function chi(n){
    const r=mod(n,p);if(!r)throw Error("zero has no unit character");
    if(memo.has(r))return memo.get(r);
    const b=power(r,(p-1n)/3n,p),c=roots.indexOf(b);
    if(c<0)throw Error("nonprime modulus");
    memo.set(r,c);return c;
  }
  function eisensteinUnit(A,B,w){
    const norm=A*A-A*B+B*B, bound=unitAtPrime(norm,p)[0];
    let m=p,lift=w;
    // precision p^(v_p(norm)+1) also suffices if one component vanishes mod p.
    for(let j=0;j<bound;j++){
      const quotient=(lift*lift+lift+1n)/m;
      const correction=mod(-quotient*power(2n*lift+1n,p-2n,p),p);
      lift+=m*correction;m*=p;
      if((lift*lift+lift+1n)%m!==0n)throw Error("root lift failure");
    }
    const val=mod(A+B*lift,m);
    if(!val)throw Error("insufficient precision");
    const [e,u]=unitAtPrime(val,p);return [e,chi(u)];
  }
  const units=GAP.map(g=>{let [v,u]=unitAtPrime(g,p);return [v,chi(u)]});
  const out=[];
  for(const cover of COVERS){
    const kval=cover.delta.map(([a,b],j)=>[1,2].map(k=>{
      const g=BigInt(j===2?cover.g:1);
      return eisensteinUnit(g*BigInt(a),g*BigInt(b),roots[k]);
    }));
    const successes=[];
    for(let i=0;i<3;i++)for(let j=0;j<3;j++){
      const r=roots[i],s=roots[j],pairs=[[1n,r],[1n,s],[r,s]];
      let wanted=-1,ok=true;
      for(let k=0;k<3&&ok;k++)for(let el=0;el<2&&ok;el++){
        const [R,S]=pairs[k],w=roots[el+1],[gv,gchi]=units[k];
        const [kv,kchi]=kval[k][el],L=mod(S-w*R,p);
        const vv=L===0n?gv+3:0; // e=1 is minimal; all e>=1 give the same test for these triples.
        if(vv<kv||(vv-kv)%3!==0){ok=false;break}
        const co=L===0n?(gchi-chi(3n*w*w*R*R)+3)%3:chi(L);
        const need=(kchi-co+3)%3;
        if(wanted<0)wanted=need;
        if(wanted!==need)ok=false;
      }
      if(ok){
        const pattern=i===0?(j===0?"same":"XY"):(j===0?"XZ":(i===j?"YZ":"distinct"));
        successes.push({r_exp:i,s_exp:j,pattern,x_character:wanted});
      }
    }
    out.push(successes);
  }
  return {prime:String(p),omega:String(t),signatures:out};
}
function auditLocal(cap){
  const sieve=new Uint8Array(cap+1),summary=COVERS.map(x=>({
    cover:x.name,allowed:0,patterns:Object.fromEntries(NAMES.map(n=>[n,0])),
    masks:{},first_witness:{}
  })),special=[],primeDensities=[0,0,0,0],goodCounts=[0,0,0,0];
  let count=0;
  for(let p=2;p<=cap;p++){
    if(sieve[p])continue;
    if(p*p<=cap)for(let j=p*p;j<=cap;j+=p)sieve[j]=1;
    if(p%3!==1)continue;
    const r=splitLocal(p);count++;let num=0;
    for(const [i,sign] of r.signatures.entries()){
      const S=summary[i],types=new Set(sign.map(x=>x.pattern));
      if(sign.length){S.allowed++;num++}
      const mask=NAMES.reduce((v,n,i)=>v+(types.has(n)?2**i:0),0);
      S.masks[mask]=(S.masks[mask]||0)+1;
      for(const n of types){S.patterns[n]++;if(!(n in S.first_witness))S.first_witness[n]=p}
    }
    primeDensities[num]++;
    if(![7,19,31,61,103,163].includes(p))goodCounts[num]++;
    if(p<=163)special.push(r);
  }
  return {cap,split_primes:count,summary,number_of_covers_supported:primeDensities,good_number_of_covers_supported:goodCounts,small_primes:special};
}

function directLift(pNumber,e=1) {
 const p=BigInt(pNumber), ex=(p-1n)/3n;
 const canon=n=>((n%p)+p)%p;
 function pow(n,k){let v=1n;n=canon(n);while(k){if(k&1n)v=v*n%p;n=n*n%p;k>>=1n}return v}
 let omegaN=2;while((omegaN*omegaN+omegaN+1)%pNumber)omegaN++;
 const omega=BigInt(omegaN), roots=[1n,omega,omega*omega%p], nDigits=3*e+2,M=p**BigInt(nDigits),Q=p**BigInt(e);
 function rootCube(A,r){
   let b=canon(r),m=p,inv=pow(3n*b*b,p-2n);
   for(let k=1;k<nDigits;k++){const d=canon(-((b*b*b-A)/m)*inv);b+=m*d;m*=p}
   if((b*b*b-A)%M!==0n)throw Error("cube Hensel failure");return b;
 }
 function vu(n){
   n=((n%M)+M)%M;if(!n)throw Error("indeterminate unit");let v=0;
   while(n%p===0n){v++;n/=p}return [v,pow(n,ex)];
 }
 const em=[rootCube(1n,roots[1]),rootCube(1n,roots[2])],G=[721n,35929n,35208n];
 const constants=[[[9n,-2n],[33n,-2n],[33n,-9n]],[[16n,-15n],[34n,-15n],[34n,-16n]],[[1n,-1n],[1n,-1n],[1n,-1n]]];
 const cols=constants.map(c=>c.map(([a,b])=>em.map(w=>vu(a+b*w))));
 let c=2n;while(pow(c,ex)===1n)c++;
 const allowed=[[],[],[]];
 for(const X of [1n,c,c*c]){
   const Y=roots.map(r=>rootCube(X**3n+G[0]*Q**3n,r*X));
   const Z=roots.map(s=>rootCube(X**3n+G[1]*Q**3n,s*X));
   for(let i=0;i<3;i++)for(let j=0;j<3;j++){
     const pairs=[[X,Y[i]],[X,Z[j]],[Y[i],Z[j]]];
     const actual=pairs.map(([U,V])=>em.map(w=>vu(V-w*U)));
     for(let b=0;b<cols.length;b++){
        if(actual.every((row,k)=>row.every(([v,u],l)=>{const [v0,u0]=cols[b][k][l];return (v-v0)>=0&&(v-v0)%3===0&&u===u0})))
          allowed[b].push([Number(roots[i]),Number(roots[j]),Number(pow(X,ex))].join(","));
     }
   }
 }
 return allowed.map(xs=>xs.sort());
}
function compare(cap){
 let n=0;
 const sieve=new Uint8Array(cap+1);
 for(let p=2;p<=cap;p++){
   if(sieve[p])continue;
   if(p*p<=cap)for(let j=p*p;j<=cap;j+=p)sieve[j]=1;
   if(p%3!==1)continue;
   const a=splitLocal(p),r=BigInt(a.omega),P=BigInt(p),rr=[1n,r,r*r%P];
   const sig=a.signatures.map(v=>v.map(t=>[rr[t.r_exp],rr[t.s_exp],rr[t.x_character]].join(",")).sort());
   const b=directLift(p);
   if(JSON.stringify(sig)!==JSON.stringify(b))throw Error("p="+p);
   if([7,19,31,61,79,103,109,163,379,937,1009].includes(p)&&JSON.stringify(sig)!==JSON.stringify(directLift(p,2)))throw Error("e2="+p);
   n++;
 }
 return n;
}

function optimize(cap){
const sieve=new Uint8Array(cap+1),patterns=["XY","XZ","YZ","distinct"];
const best=COVERS.map(()=>Array(16).fill(null));
const first=COVERS.map(()=>Object.fromEntries(patterns.map(n=>[n,[]])));
for(const b of best)b[0]={prod:1n,items:[]};
let last=0,splitTotal=0;
for(let p=2;p<=cap;p++){
 if(sieve[p])continue;if(p*p<=cap)for(let j=p*p;j<=cap;j+=p)sieve[j]=1;
 if(p%3!==1)continue;splitTotal++;last=p;
 const r=splitLocal(p);
 for(let i=0;i<3;i++){
  const old=best[i].slice(),types=new Set(r.signatures[i].map(x=>x.pattern));
  for(let k=0;k<4;k++)if(types.has(patterns[k])){
   if(first[i][patterns[k]].length<4)first[i][patterns[k]].push(p);
   for(let mask=0;mask<16;mask++)if(!(mask&(1<<k))&&old[mask]){
    const prod=old[mask].prod*BigInt(p),M=mask|(1<<k);
    if(!best[i][M]||prod<best[i][M].prod)best[i][M]={prod,items:old[mask].items.concat([[patterns[k],p]])};
   }
  }
 }
 if(first.every(x=>Object.values(x).every(arr=>arr.length===4)))break;
}
return {last,splitTotal,first,best:best.map(x=>x[15]&&({min:String(x[15].prod),items:x[15].items}))}
}

function enumerateCores(cap,first) {
  const pats=["XY","XZ","YZ","distinct"];
  const elig=COVERS.map(()=>pats.map(()=>[]));
  const limits=COVERS.map((cover,i)=>pats.map((pat,slot)=>{
    let best=Infinity;
    function pick(pos,used,prod){
      if(pos===4){best=Math.min(best,prod);return}
      if(pos===slot){pick(pos+1,used,prod);return}
      for(const p of first[i][pats[pos]])if(!used.includes(p))pick(pos+1,used.concat(p),prod*p);
    }
    pick(0,[],1);return Math.floor(cap/best);
  }));
  const max=Math.max(...limits.flat()), sieve=new Uint8Array(max+1);
  for(let p=2;p<=max;p++){
    if(sieve[p])continue;
    if(p*p<=max)for(let n=p*p;n<=max;n+=p)sieve[n]=1;
    if(p%3!==1)continue;
    const s=splitLocal(p);
    for(let i=0;i<3;i++)for(let k=0;k<4;k++)if(p<=limits[i][k]&&s.signatures[i].some(v=>v.pattern===pats[k]))elig[i][k].push(p);
  }
  const parallel=[], lists=[];
  for(let i=0;i<3;i++){
    const table=elig[i],cores=new Map(),qSet=new Set();
    const order=[0,1,2,3].sort((k,l)=>table[k].length-table[l].length);
    const low=[1,1,1,1,1];for(let k=3;k>=0;k--)low[k]=low[k+1]*(table[order[k]][0]||Infinity);
    function rec(pos,chosen,prod){
      if(pos===4){cores.set(prod,(cores.get(prod)||0)+1);return}
      for(const p of table[order[pos]]){
        if(p>Math.floor(cap/(prod*low[pos+1])))break;
        if(!chosen.includes(p))rec(pos+1,chosen.concat(p),prod*p);
      }
    }
    rec(0,[],1);
    let fitted=0,ways=0,fittedWays=0;
    const factor=i===2?6:1;
    const radicals=[...cores.keys()].sort((a,b)=>a-b);
    for(const r of radicals){
      ways+=cores.get(r);if(factor*r>cap)continue;
      fitted++;fittedWays+=cores.get(r);
      for(let m=1;m<=Math.floor(cap/(factor*r));m++){
        if(i!==2&&(m%2===0||m%3===0))continue;
        qSet.add(factor*r*m);
      }
    }
    parallel.push({cover:COVERS[i].name,eligible_list_lengths:table.map(L=>L.length),distinct_raw_cores:cores.size,raw_assignments:ways,cores_with_branch_factor:fitted,assignments_with_branch_factor:fittedWays,q:qSet.size});
    lists.push({cores:radicals,q:[...qSet].sort((a,b)=>a-b)});
  }
  return {cap,p_limit:max,limits,summary:parallel,lists};
}

function localReceipt(){
  const opt=optimize(1000000);
  if(opt.first.some(row=>Object.values(row).some(arr=>arr.length<4)))throw Error("minimum proof incomplete");
  return {character_tests:opt,independent_direct_lifted_primes:compare(opt.last),
    direct_tests_at_exponent_two:[7,19,31,61,79,103,109,163,379,937,1009],
    first_examples:auditLocal(163).small_primes};
}

module.exports={optimize,enumerateCores};
if(require.main===module)console.log(JSON.stringify(localReceipt(),null,2));
