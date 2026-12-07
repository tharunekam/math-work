"use strict";
function auditPhaseWindows(){
  "use strict";
  const mod=(a,b)=>((a%b)+b)%b, floor=(a,b)=>(a-mod(a,b))/b;
  const check=(t,s)=>{if(!t)throw Error(s)};
  let configurations=0,phaseChecks=0,paths=0,energyChecks=0,supportChecks=0,chunks=0,blockRowChecks=0,siteBlockChecks=0,negativeControls=0;
  const primes=[3n,5n,7n,11n,13n];
  const allowed=p=>new Set([0n,mod(p-1n,p)]);
  for(const X of [40,70,110])for(const L of [4,6,8])for(const start of [-1000n,0n,10n**34n+11n]){
    const D=[];
    for(let e=BigInt(Math.floor(X/2)+1);e<=BigInt(X);e++){
      const factors=primes.filter(p=>e%p===0n);if(!factors.length)continue;
      const residues=Array.from({length:Number(e)},(_,i)=>BigInt(i)).filter(a=>factors.every(p=>allowed(p).has(a%p)));
      const a=residues[Number(e%BigInt(residues.length))], b=start+mod(a-start,e);
      const row=Array.from({length:L},(_,j)=>b+BigInt(j)*e);
      D.push({e,p:factors[0],a,b,row});
      for(const u of row)for(const p of factors){check(allowed(p).has(mod(u,p)),"phase membership");phaseChecks++}
    }
    const site=new Map();
    for(const d of D)for(const u of d.row){if(!site.has(u))site.set(u,[]);site.get(u).push(d)}
    const V=new Set([...site].filter(([,g])=>g.length>=2).map(([u])=>u));
    for(const u of V){
      const g=site.get(u),support=primes.filter(p=>allowed(p).has(mod(u,p))).length;
      check(new Set(g.map(d=>d.p)).size<=support,"phase support");supportChecks++;
      for(const e of g)for(const d of g)if(d.e!==e.e&&d.p===e.p){
        const i=e.row.indexOf(u);
        for(let j=i%2;j<L;j+=2)if(j!==i){
          const w=e.row[j],x=(u+w)/2n;if(!V.has(x)||!V.has(w))continue;
          check(mod(x,e.p)===mod(u,e.p)&&mod(w,e.p)===mod(u,e.p)&&mod(w-2n*x+d.a,d.e)===0n,"shifted marked identity");paths++;
        }
      }
    }
    for(const d of D){
      const q=d.p,r=mod(d.a,q),C=new Map();
      for(const u of V)if(mod(u,q)===r){const b=mod(u,d.e);C.set(b,(C.get(b)||0n)+1n)}
      let E=0n,J=0n;for(const [b,c] of C){E+=c*c;J+=c*(C.get(mod(2n*b-d.a,d.e))||0n)}
      check(J*J<=2n*E*E,"shifted doubling bound");energyChecks++;
    }
    const M=BigInt(X*L),blocks=new Map(),pointBlocks=new Map();
    for(const d of D){
      const begin=d.b+BigInt(Number(d.e%5n)-2)*M*d.e;
      for(let t=0;t<7;t++){
        const first=begin+BigInt(t*L)*d.e,B=floor(first,M);
        if(!blocks.has(B))blocks.set(B,new Map());
        const R=blocks.get(B);R.set(d.e,(R.get(d.e)||0)+1);chunks++;
        for(let j=0;j<L;j++){
          const x=first+BigInt(j)*d.e;check(B*M<=x&&x<(B+2n)*M,"chunk localization");
          if(!pointBlocks.has(x))pointBlocks.set(x,new Set());pointBlocks.get(x).add(B);
        }
      }
    }
    for(const R of blocks.values())for(const v of R.values()){check(v<=2,"chunk repeat");blockRowChecks++}
    for(const B of pointBlocks.values()){check(B.size<=2,"site count");siteBlockChecks++}
    configurations++;
  }
  try{check(allowed(5n).has(2n),"invalid residue control")}catch(e){negativeControls++}
  check(paths>0&&negativeControls===1,"nonvacuous audit");
  return {configurations,phaseChecks,paths,energyChecks,supportChecks,chunks,blockRowChecks,siteBlockChecks,negativeControls};
}
console.log(JSON.stringify(auditPhaseWindows(),null,2));
