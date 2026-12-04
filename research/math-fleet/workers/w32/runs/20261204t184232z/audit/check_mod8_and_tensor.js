"use strict";

// Run: node check_mod8_and_tensor.js
// Exact modulus-eight triples plus a separately labeled weighted diagnostic.
// No Lean or unrestricted weighted claim is made.

function analyzePalette(m, palette, stateCap, operationCap) {
  const start=Date.now(), n=m*m, full=(1n<<BigInt(n))-1n, set=new Set(palette);
  if(n>64)throw new Error('This exact popcount implementation supports at most 64 points');
  const points=Array.from({length:n},(_,i)=>[Math.floor(i/m),i%m]);
  const mod=x=>(x%m+m)%m;
  const bits=points.map((_,j)=>1n<<BigInt(j));
  const bitIndex=new Map(bits.map((b,j)=>[b,j]));
  const rows=points.map(([x,y])=>points.reduce((acc,[u,v],j)=>
    set.has(mod((x-u)*(y-v)))?acc|bits[j]:acc,0n));
  const pop32=x=>{x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return(((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
  const card=x=>pop32(Number(x&0xffffffffn))+pop32(Number(x>>32n));
  const states=[full], seen=new Set(states);let operations=0,complete=true,stoppedRow=null;
  outer:for(let r=0;r<n;r++){
    const previousLength=states.length;
    for(let j=0;j<previousLength;j++){
      if(++operations>operationCap){complete=false;stoppedRow=r;break outer;}
      const s=states[j]&rows[r];
      if(!seen.has(s)){seen.add(s);states.push(s);if(states.length>=stateCap){complete=false;stoppedRow=r;break outer;}}
    }
  }
  let maximum=0,bestA=0n,bestB=0n;
  for(const bmask of states){
    let amask=full,left=bmask;
    while(left!==0n){const bit=left&(-left);amask&=rows[bitIndex.get(bit)];if(amask===0n)break;left^=bit;}
    const area=card(amask)*card(bmask);
    if(area>maximum){maximum=area;bestA=amask;bestB=bmask;}
  }
  const coords=mask=>points.filter((_,j)=>(mask&bits[j])!==0n);
  const A=coords(bestA), B=coords(bestB);
  const actualPalette=[...new Set(A.flatMap(([x,y])=>B.map(([u,v])=>mod((x-u)*(y-v)))))].sort((a,b)=>a-b);
  if(actualPalette.some(d=>!set.has(d)))throw Error("Invalid witness");
  return{modulus:m,palette,degree:card(rows[0]),target:m*m*palette.length*palette.length,
    complete,stoppedRow,states:states.length,intersectionOperations:operations,maximum,
    witness:{A,B,actualPalette},elapsedMs:Date.now()-start,resourceCaps:{stateCap,operationCap}};
}


function gcd(a,b) { while(b) { const r=a%b; a=b; b=r; } return a; }

function modulusEightTriples() {
  const m=8,k=3, units=Array.from({length:m},(_,u)=>u).filter(u=>gcd(u,m)===1);
  const fibers=Array(m).fill(0);
  for(let x=0;x<m;x++)for(let y=0;y<m;y++)fibers[x*y%m]++;
  const triples=[];
  for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)triples.push([a,b,c]);
  const mask=D=>D.reduce((s,d)=>s|(1<<d),0), classes=new Map();
  for(const D of triples) {
    const orbit=[...new Set(units.map(u=>mask(D.map(d=>u*d%m))))].sort((a,b)=>a-b);
    const rep=orbit[0];
    if(!classes.has(rep))classes.set(rep,{
      representative:Array.from({length:m},(_,d)=>d).filter(d=>rep&(1<<d)),
      orbitMasks:orbit,members:[]});
    classes.get(rep).members.push(D);
  }

  const records=[],target=m*m*k*k;
  let complete=true,violation=false,prunedOrbits=0,prunedPalettes=0,searchedPalettes=0;
  for(const c of classes.values()) {
    const degree=c.representative.reduce((s,d)=>s+fibers[d],0);
    if(degree<=m*k) {
      records.push({...c,degree,certificate:"fiber_cap",upperBound:degree*degree,target});
      prunedOrbits++;prunedPalettes+=c.members.length;
    } else {
      const r=analyzePalette(m,c.representative,250000,8000000);
      records.push({...c,certificate:"exact_closure",...r,upperBound:r.complete?r.maximum:null});
      searchedPalettes+=c.members.length;
      if(!r.complete)complete=false;
      if(r.maximum>target)violation=true;
    }
  }
  return{modulus:m,paletteSize:k,target,nonemptyTriples:triples.length,
    units,fiberCounts:fibers,unitOrbits:classes.size,prunedOrbits,prunedPalettes,
    searchedOrbits:classes.size-prunedOrbits,searchedPalettes,
    complete,violation,records};
}

function weightedCheck(p,f,g) {
  const n=p*p,h=Array(p).fill(0);let sf=0,sg=0;
  for(let i=0;i<n;i++) {
    sf+=f[i]*f[i];sg+=g[i]*g[i];
    for(let j=0;j<n;j++) {
      const d=(((Math.floor(i/p)-Math.floor(j/p))*(i%p-j%p))%p+p)%p;
      h[d]=Math.max(h[d],f[i]*g[j]);
    }
  }
  const hs=h.reduce((s,x)=>s+x,0);
  return{left:sf*sg,right:p*p*hs*hs,h};
}

function weightedProbe() {
  const vectors=[];
  for(let code=0;code<256;code++) {
    let c=code,a=[];
    for(let i=0;i<4;i++){a.push(c%4);c=Math.floor(c/4);}
    vectors.push(a);
  }
  let pairs=0,violation=null;
  outer:for(const f of vectors)for(const g of vectors) {
    pairs++;
    const r=weightedCheck(2,f,g);
    if(r.left>r.right){violation={p:2,f,g,...r};break outer;}
  }
  let seed=0x51f22b7d;
  const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
  let randomPairs=0,randomViolation=null;
  for(let t=0;t<200000;t++) {
    const f=Array.from({length:9},()=>rnd()%7),g=Array.from({length:9},()=>rnd()%7);
    randomPairs++;
    const r=weightedCheck(3,f,g);
    if(r.left>r.right){randomViolation={p:3,f,g,...r};break;}
  }
  return{
    exact_p2:{weights:[0,1,2,3],vectors:vectors.length,pairs,violation},
    sampled_p3:{pairs:randomPairs,seed:"0x51f22b7d",
      generator:"uint32 LCG: s=1664525*s+1013904223; each coordinate s mod 7",
      weights:[0,1,2,3,4,5,6],violation:randomViolation},
    limitation:"The p=2 result concerns only the displayed finite weight alphabet. The p=3 result is a deterministic sample, not exhaustive. Neither proves the unrestricted weighted inequality."
  };
}

console.log(JSON.stringify({mod8:modulusEightTriples(),weightedProbe:weightedProbe()},null,2));
