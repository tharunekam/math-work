"use strict";
function arrayOfIntegers(raw,key) {
  const hit=raw.match(new RegExp('"'+key+'"\\s*:\\s*\\[([^\\]]+)\\]'));
  return hit[1].split(",").map(s=>BigInt(s.trim()));
}
function fibOrbit(p,period) {
  let a=0n,b=1n;const f=[];
  for(let i=0;i<period;i++){f.push(a);[a,b]=[b,(a+b)%p];}
  if(a!==0n||b!==1n)throw Error("period");
  return f;
}
function hitPositions(p,r,t) {
  const f=fibOrbit(p,t),roots=new Map(),hits=[];
  for(let j=0;j<t;j++){const z=f[j]**2n%p;if(!roots.has(z))roots.set(z,[]);roots.get(z).push(j);}
  for(let i=0;i<t;i++)for(const j of roots.get((r-f[i]+p)%p)??[])hits.push(t*i+j);
  return hits;
}
function solve(raw) {
  const ps=arrayOfIntegers(raw,"primes"),rs=arrayOfIntegers(raw,"residues");
  const t=720,u=28,T=5040,parity=Number(rs[0]),base=new Uint8Array(t*t),bin=new Uint8Array(t*t);
  for(let i=0;i<t;i++)for(let j=0;j<t;j++){
    const x=i%3!==0,y=j%3!==0,id=i*t+j;bin[id]=(i%4)*4+j%4;
    if((!x&&!y)||((Number(x)+Number(y))%2===parity))base[id]=100;
  }
  const old=ps.slice(1).map((p,i)=>({p,r:rs[i+1],hits:hitPositions(p,rs[i+1],t)}));
  for(const e of old)for(const id of e.hits)base[id]++;
  const f=fibOrbit(377n,u),add=[];
  for(let w=0;w<377;w++){
    const counts=new Uint8Array(16);
    for(let i=0;i<u;i++)for(let j=0;j<u;j++){
      const v=BigInt(w)-f[i]-f[j]**2n;
      if(v%13n!==0n && v%29n!==0n)counts[(i%4)*4+j%4]++;
    }
    add.push(counts);
  }
  let active=old.slice();
  function info(live,excluded=null) {
    const m=Array(16).fill(0);
    for(let i=0;i<base.length;i++)if(!base[i])m[bin[i]]++;
    if(excluded)for(const i of excluded.hits)if(base[i]===1)m[bin[i]]++;
    let C=Infinity,index=0;
    for(let w=0;w<add.length;w++){
      const v=add[w].reduce((sum,k,b)=>sum+k*m[b],0);
      if(v<C){C=v;index=w;}
    }
    const q=live.reduce((a,b)=>a*b.p,754n),phi=live.reduce((a,b)=>a*(b.p-1n),12n*28n);
    const weight=Number(q)*C/(2*T*T*Number(phi));
    return {q,phi,C,index,kappa:weight/(Math.log((1+Math.sqrt(5))/2)**2)};
  }
  function pack(live,row){
    const constraints=[{p:2n,r:BigInt(parity)},...live.map(({p,r})=>({p,r})),{p:13n,r:BigInt(row.index%13)},{p:29n,r:BigInt(row.index%29)}].sort((a,b)=>a.p<b.p?-1:1);
    let r=0n,m=1n;
    for(const c of constraints){
      let a=m%c.p,b=c.p,x=1n,y=0n;
      while(b){const k=a/b;[a,b]=[b,a-k*b];[x,y]=[y,x-k*y];}
      if(a!==1n)throw Error("non-coprime moduli");
      const z=((c.r-r)*x%c.p+c.p)%c.p;r+=m*z;m*=c.p;
    }
    if(m!==row.q)throw Error("CRT");
    return {period:T,parity,residue:r.toString(),modulus:m.toString(),C:row.C,primes:constraints.map(a=>a.p.toString()),residues:constraints.map(a=>a.r.toString()),kappa:row.kappa};
  }
  const outcomes=[pack(active,info(active))];
  while(active.length){
    const good=[];
    for(const cut of active){
      const keep=active.filter(e=>e!==cut);
      const result=info(keep,cut);
      if(result.kappa<0.99999)good.push({cut,keep,result});
    }
    if(!good.length)break;
    good.sort((a,b)=>a.cut.p>b.cut.p?-1:1);
    const {cut,keep,result}=good[0];
    for(const id of cut.hits)base[id]--;
    active=keep;
    outcomes.push(pack(active,result));
  }
  return {initial:outcomes[0],compact:outcomes.at(-1),numberOfRemovedPrimes:outcomes.length-1};
}

if(require.main===module){const fs=require("node:fs");console.log(JSON.stringify(solve(fs.readFileSync(process.argv[2],"utf8")),null,2));}
