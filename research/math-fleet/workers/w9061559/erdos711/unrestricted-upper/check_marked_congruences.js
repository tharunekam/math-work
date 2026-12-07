"use strict";

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return Math.abs(a);
}

function mod(a, m) { return ((a % m) + m) % m; }

function mobius(n) {
  let sign = 1;
  for (let p=2; p*p<=n; ++p) if (n%p===0) {
    n/=p;
    if (n%p===0) return 0;
    sign=-sign;
  }
  return n===1 ? sign : -sign;
}

function ramanujan(h, n) {
  let s=0;
  for (let d=1; d<=h; ++d) if (h%d===0 && n%d===0) s+=d*mobius(h/d);
  return s;
}

function testCharacters() {
  let boxes=0, terms=0, hits=0;
  for (let k=1;k<=20;++k) {
    const kernel = Array.from({length:k},(_,n)=>{
      let sum=0;
      for(let h=1;h<=k;++h) if(k%h===0) sum+=ramanujan(h,n);
      return sum;
    });
    for(let a=1;a<=8;++a) for(let b=1;b<=7;++b) for(const shift of [-21,-1,0,5,34]) {
      const lowerI=(3*a+shift)%8, lowerJ=(2*b-shift)%9;
      const U=1+(a+k)%11, V=1+(b+k)%13;
      let n=0,s=0;
      for(let i=lowerI;i<lowerI+U;++i) for(let j=lowerJ;j<lowerJ+V;++j) {
        const x=mod(a*i-b*j-shift,k);
        if(x===0) ++n;
        s+=kernel[x]; ++terms;
      }
      if(s!==k*n) throw Error("character orthogonality for a translated box");
      ++boxes; hits+=n;
    }
  }
  return {boxes,index_pairs:terms,congruence_hits:hits};
}

function testConfiguration(X,L,start) {
  const D=Array.from({length:X-Math.floor(X/2)},(_,i)=>i+Math.floor(X/2)+1);
  const rows=new Map(D.map(e=>[e,Array.from({length:L},(_,j)=>e*(Math.ceil(start/e)+j))]));
  const degree=new Map();
  for(const row of rows.values()) for(const z of row) degree.set(z,1+(degree.get(z)||0));
  const occupied=[...degree].filter(([,h])=>h>=2).map(([z])=>z);
  const occupiedSet=new Set(occupied);
  const qlist=[1,3,5,7,15,21,35,105];
  let energyChecks=0, compressedChecks=0, marked=0, weighted=0;
  for(const q of qlist) {
    let energy=0,diag=0,off=0;
    const eligible=D.filter(d=>d%q===0);
    for(const d of eligible) {
      const counts=new Map();
      for(const u of occupied) if(u%q===0) counts.set(mod(u,d),1+(counts.get(mod(u,d))||0));
      for(const c of counts.values()) energy+=c*c;
    }
    const weights=new Map();
    const weight=gap=>{
      if(!weights.has(gap)) weights.set(gap,eligible.filter(d=>gap%d===0).length);
      return weights.get(gap);
    };
    for(const u of occupied) if(u%q===0) for(const v of occupied) if(v%q===0) {
      if(u===v) diag+=eligible.length; else off+=weight(Math.abs(v-u));
    }
    if(energy!==diag+off) throw Error("restricted energy identity");
    ++energyChecks;
    let raw=0,comp=0;
    for(const e of D) for(const f of D) {
      const ve=rows.get(e).filter(v=>v%q===0);
      const uf=rows.get(f).filter(u=>u%q===0);
      if(!ve.length||!uf.length) continue;
      const a=e/gcd(e,q), b=f/gcd(f,q), base=(ve[0]-uf[0])/q;
      for(let i=0;i<ve.length;++i) for(let j=0;j<uf.length;++j) {
        const gap=Math.abs(ve[i]-uf[j]);
        if(!gap)continue;
        if(ve[i]/q!==ve[0]/q+a*i || uf[j]/q!==uf[0]/q+b*j) throw Error("compression");
        raw+=weight(gap);
        for(let k=1;k<=2*L;++k) {
          if(k*X/2<gap && gap<=k*X && (base+a*i-b*j)%k===0) ++comp;
        }
      }
    }
    if(raw!==comp) throw Error("signed divisor/compressed congruence counts");
    ++compressedChecks; weighted+=raw;
    if(q!==1) for(const e of eligible) {
      const row=rows.get(e);
      for(let i=0;i<L;++i) for(let j=i%2;j<L;j+=2) if(i!==j) {
        const u=row[i],w=row[j],x=(u+w)/2;
        if(![x,w,u].every(v=>occupiedSet.has(v)))continue;
        for(const d of eligible) if(d!==e && rows.get(d).includes(u)) {
          if(x%q || w%q || mod(w-2*x,d)!==0)throw Error("marked midpoint");
          ++marked;
        }
      }
    }
  }
  return {X,L,start,energy_checks:energyChecks,compressed_counts:compressedChecks,
          marked_midpoints:marked,weighted_ordered_pairs:weighted};
}

function main() {
  return {character_boxes:testCharacters(), configurations:
    [[32,8,-319],[45,10,0],[70,8,6411],[84,12,25200],[96,14,-67290]]
      .map(params=>testConfiguration(...params))};
}

if(require.main===module) process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports={main};
