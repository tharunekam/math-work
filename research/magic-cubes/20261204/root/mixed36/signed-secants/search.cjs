"use strict";

function signedStrips(H) {
  function gcd(x,y) {
    x=Math.abs(x); y=Math.abs(y);
    while (y) [x,y]=[y,x%y];
    return x;
  }
  const gaps=new Map();
  for (let a=-H;a<H;a++) for (let b=a+1;b<=H;b++) {
    const gap=b*b*b-a*a*a;
    if (!gaps.has(gap)) gaps.set(gap,[]);
    gaps.get(gap).push([a,b]);
  }
  const seeds=[];
  for (const pairs of gaps.values()) {
    // Within a fixed gap the enumeration orders both coordinates increasingly.
    for (let i=0;i<pairs.length;i++) for(let j=i+1;j<pairs.length;j++) {
      for(let k=j+1;k<pairs.length;k++) {
        const rows=[pairs[i],pairs[j],pairs[k]];
        const seed=rows.map(r=>r[0]).concat(rows.map(r=>r[1]));
        if(seed.reduce(gcd,0)===1) seeds.push(seed);
      }
    }
  }
  return seeds;
}

function tangentStrips(bound) {
  const gcd=(x,y)=>{x=x<0n?-x:x; y=y<0n?-y:y; while(y)[x,y]=[y,x%y];return x;};
  function normalize(P){
    const g=P.reduce(gcd,0n)*(P[2]<0n?-1n:1n);
    return P.map(x=>x/g);
  }
  // The affine tangent at (a/c,b/c) meets the same diagonal cubic a third time here.
  function tangent([a,b,c]){
    const A=a**3n,B=b**3n;
    return normalize([a*(A-2n*B),b*(B-2n*A),c*(A+B)]);
  }
  const unique=new Map();
  let basePairs=0, largest=0n;
  for(let i=-bound;i<bound;i++)for(let j=i+1;j<=bound;j++){
    const a=BigInt(i),b=BigInt(j);
    if(!a||!b||a+b<=0n||gcd(a,b)!==1n)continue;
    basePairs++;
    const G=b**3n-a**3n;
    const P=[a,b,1n],Q=tangent(P);
    if(!Q[2]||Q[0]+Q[1]===0n)continue;
    const R=tangent(Q),points=[P,Q,R];
    if(points.some(([x,y,z])=>z<=0n||y**3n-x**3n!==G*z**3n))throw Error("bad tangent");
    const lcm=points.reduce((m,t)=>m/gcd(m,t[2])*t[2],1n);
    for(let mask=0;mask<8;mask++){
      const pairs=points.map(([x,y,z],k)=>((mask>>k)&1?[-y,-x]:[x,y]).map(v=>v*(lcm/z)));
      pairs.sort((p,q)=>p[0]<q[0]?-1:p[0]>q[0]?1:0);
      if(pairs[0][0]===pairs[1][0]||pairs[1][0]===pairs[2][0])continue;
      const raw=pairs.map(t=>t[0]).concat(pairs.map(t=>t[1]));
      const divisor=raw.reduce(gcd,0n), seed=raw.map(x=>x/divisor);
      const gaps=seed.slice(0,3).map((x,k)=>seed[3+k]**3n-x**3n);
      if(new Set(gaps).size!==1||gaps[0]<=0n)throw Error("strip check");
      unique.set(seed.join(","),seed);
      for(const v of seed){const av=v<0n?-v:v;if(av>largest)largest=av;}
    }
  }
  return {seeds:[...unique.values()],basePairs,maxHeight:String(largest)};
}

function search(seeds) {
  const p=1009;
  const mod=x=>typeof x==='bigint'?Number((x%1009n+1009n)%1009n):(x%p+p)%p;
  const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  const width=12, variantCount=seeds.length*perms.length;
  const variants=new Int32Array(width*variantCount);
  for(let k=0;k<variantCount;k++){
    const seed=seeds[Math.floor(k/6)], perm=perms[k%6];
    for(let i=0;i<3;i++){
      const u=mod(seed[perm[i]]),v=mod(seed[3+perm[i]]),off=width*k+i;
      variants[off]=mod(v-u); variants[off+3]=mod(v*v-u*u);
      variants[off+6]=mod(v); variants[off+9]=mod(v*v);
    }
  }
  const stats={primitiveSignedStrips:seeds.length,
    allPositiveSeeds:seeds.filter(s=>s.every(x=>x>0)).length,
    seedsWithCrossingZeroPair:seeds.filter(s=>s.some((x,i)=>i<3&&x<0&&s[3+i]>0)).length,
    presentations:0,modularSurvivors:0,exactRankTwo:0,exactRankZero:0,
    exactRankOneEndpoint:0,isolatedInterior:0,interiorWithRepeatedRoots:0,
    interiorDistinctSigned:0,positiveWitnesses:[]};
  function exact(seed,k){
    const other=seeds[Math.floor(k/6)], perm=perms[k%6];
    const P=[],Q=[];
    for(let i=0;i<3;i++) for(let j=0;j<3;j++){
      P.push(BigInt(seed[(j===2?3:0)+i]));
      Q.push(BigInt(other[(j===0?0:3)+perm[i]]));
    }
    const diff=(x,i,j)=>x[3*i+j]+x[0]-x[3*i]-x[j];
    function rectangles(x){return [diff(x,1,1),diff(x,1,2),diff(x,2,1),diff(x,2,2)];}
    const l=rectangles(P.map((x,n)=>x*x*Q[n]));
    const m=rectangles(P.map((x,n)=>x*Q[n]*Q[n]));
    const pivot=l.findIndex((x,i)=>x!==0n||m[i]!==0n);
    if(pivot===-1){stats.exactRankZero++;return;}
    const s=m[pivot],t=-l[pivot];
    if(l.some((x,i)=>s*x+t*m[i]!==0n)){stats.exactRankTwo++;return;}
    if(s===0n||t===0n){stats.exactRankOneEndpoint++;return;}
    stats.isolatedInterior++;
    let grid=P.map((x,i)=>s*x+t*Q[i]);
    if(rectangles(grid.map(x=>x**3n)).some(x=>x!==0n)) throw Error("cubic validation");
    if(new Set(grid).size<9){stats.interiorWithRepeatedRoots++;return;}
    stats.interiorDistinctSigned++;
    if(grid.every(x=>x<0n))grid=grid.map(x=>-x);
    if(!grid.every(x=>x>0n))return;
    const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
    const g=grid.reduce(gcd);
    grid=grid.map(x=>x/g);
    const sq=[0,5,7,4,6,2,8,1,3].map(index=>grid[index]**3n);
    const sums=[];
    for(let i=0;i<3;i++) sums.push(sq[3*i]+sq[3*i+1]+sq[3*i+2],sq[i]+sq[3+i]+sq[6+i]);
    if(new Set(sums).size!==1)throw Error("semimagic validation");
    stats.positiveWitnesses.push({P:seed.map(String),Q:other.map(String),perm,s:String(s),t:String(t),
      normalizedGrid:grid.map(String),semimagicSum:String(sums[0])});
  }
  for(const seed of seeds){
    const a=seed.slice(0,3).map(mod), b=seed.slice(3).map(mod);
    const aa=a.map(x=>mod(x*x)),h=b.map((x,i)=>mod(x-a[i])),hh=b.map((x,i)=>mod(x*x-a[i]*a[i]));
    for(let k=0,off=0;k<variantCount;k++,off+=width){
      stats.presentations++;
      const x=variants;
      const a0=aa[0]*x[off],b0=a[0]*x[off+3];
      const a1=aa[1]*x[off+1]-a0,b1=a[1]*x[off+4]-b0;
      const a2=aa[2]*x[off+2]-a0,b2=a[2]*x[off+5]-b0;
      if((a1*b2-a2*b1)%p)continue;
      const c0=hh[0]*x[off+6],d0=h[0]*x[off+9];
      const c1=hh[1]*x[off+7]-c0,d1=h[1]*x[off+10]-d0;
      const c2=hh[2]*x[off+8]-c0,d2=h[2]*x[off+11]-d0;
      if((a1*d1-c1*b1)%p||(a1*d2-c2*b1)%p||(a2*d1-c1*b2)%p||
         (a2*d2-c2*b2)%p||(c1*d2-c2*d1)%p)continue;
      stats.modularSurvivors++;
      exact(seed,k);
    }
  }
  if(stats.exactRankZero+stats.exactRankTwo+stats.exactRankOneEndpoint+stats.isolatedInterior!==stats.modularSurvivors)
    throw Error("rank partition");
  return stats;
}

function directControl(seeds) {
  const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  const rectangle=(grid,i,j)=>grid[3*i+j]+grid[0]-grid[3*i]-grid[j];
  const cube=x=>x*x*x;
  let presentations=0, rankTwo=0;
  for(const first of seeds) for(const second of seeds) for(const perm of perms) {
    const plus=[],minus=[];
    for(let i=0;i<3;i++)for(let j=0;j<3;j++){
      const x=first[(j===2?3:0)+i],y=second[(j===0?0:3)+perm[i]];
      plus.push(cube(x+y));minus.push(cube(x-y));
    }
    const rows=[];
    for(let i=1;i<3;i++)for(let j=1;j<3;j++){
      const v=rectangle(plus,i,j),w=rectangle(minus,i,j);
      rows.push([v-w,v+w]); // Six times the two mixed coefficients.
    }
    const nonzero=rows.find(([x,y])=>x||y);
    if(nonzero&&rows.some(([x,y])=>x*nonzero[1]!==y*nonzero[0]))rankTwo++;
    presentations++;
  }
  return {signedHeight:25,primitiveSignedStrips:seeds.length,presentations,exactRankTwo:rankTwo};
}

function run(sha256) {
  const bounded=signedStrips(200);
  const tangents=tangentStrips(20);
  const union=new Map();
  for(const seed of bounded.concat(tangents.seeds))union.set(seed.join(","),seed);
  const combined=[...union.values()];
  const seedDigest=seeds=>sha256(seeds.map(s=>s.join(",")).sort().join("\n")+"\n");
  return {
    boundedRootHeight:200, tangentBaseRootHeight:20,
    tangentBasePairs:tangents.basePairs, tangentStrips:tangents.seeds.length,
    maximumPrimitiveTangentHeight:tangents.maxHeight,
    commonSeeds:bounded.length+tangents.seeds.length-combined.length,
    boundedSeedSHA256:seedDigest(bounded), tangentSeedSHA256:seedDigest(tangents.seeds),
    combinedSeedSHA256:seedDigest(combined), boundedSearch:search(bounded),
    combinedSearch:search(combined), directControl:directControl(signedStrips(25))
  };
}

const crypto=require("node:crypto");
const sha256=s=>crypto.createHash("sha256").update(s,"utf8").digest("hex");
console.log(JSON.stringify(run(sha256),null,2));
