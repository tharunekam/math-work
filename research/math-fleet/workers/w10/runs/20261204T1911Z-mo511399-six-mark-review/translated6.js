"use strict";
function bigAbs(x){return x<0n?-x:x}
function isqrt(x){if(x<0n)throw Error("negative square root");if(x<=1n)return x;let v=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){const w=(v+x/v)/2n;if(w>=v)return v;v=w}}
function elementary(xs){const e=[1n,0n,0n,0n,0n,0n,0n];for(const x of xs)for(let j=6;j>0;j--)e[j]+=x*e[j-1];return e}
function chart(xs,precomputed){const e=precomputed||elementary(xs),U=-e[1],K=4n*e[2]-e[1]*e[1],q=8n*e[3]+U*K,r=K*K-64n*e[4],s=e[5];const l1=8n*(4n*U*q-r),l2=8n*(64n*s-K*q),l3=K*r-256n*U*s;let amax=0n;if(l1===0n&&l2===0n&&l3===0n)return {amax,l1,l2,l3,reason:"negative B/C"};
if((l1>=0n&&l2>=0n&&l3>=0n)||(l1<=0n&&l2<=0n&&l3<=0n))return {amax,l1,l2,l3,reason:"plane sign"};
if(l3===0n){if(l2!==0n)amax=bigAbs(l1)/bigAbs(l2)}else{const j=3n*bigAbs(l2),k=bigAbs(l3);amax=(j+isqrt(j*j+12n*k*bigAbs(l1)))/(2n*k)}
return {amax,e,U,K,q,r,s,l1,l2,l3}}

const squares64=Array(64).fill(false);for(let i=0;i<64;i++)squares64[i*i%64]=true;
function permissibleResidues(xs, m) {
  const squares = new Uint8Array(m);
  const good = new Uint8Array(m);
  for (let j=0; j<m; ++j) squares[j*j%m] = 1;
  for (let a=0; a<m; ++a) {
    let product = 1;
    for (const x of xs) product = product * ((1+a*x)%m) % m;
    good[a] = squares[product];
  }
  return good;
}
function checkRow(row) {
  const xs = row.map(BigInt), p = chart(xs), bound=Number(p.amax);
  if (!Number.isSafeInteger(bound)) throw Error("inexact Number bound");
  const moduli = [64, 9, 5, 7, 11, 13, 17, 19, 23, 29, 31];
  const residues = moduli.map(m=>permissibleResidues(row,m));
  let pass=0, roots=0, branches=0, Dsquares=0, found=[];
  for(let smallA=1; smallA<=bound; ++smallA) {
    if(!residues.every((mask,i)=>mask[smallA%moduli[i]])) continue;
    pass++;
    const a=BigInt(smallA);
    const prod=xs.reduce((r,x)=>r*(1n+a*x),1n);if(!squares64[Number(prod&63n)])continue;const w=isqrt(prod);if(w*w!==prod)continue;roots++;const d=8n*a*a*a;
for(const sign of [-1n,1n]){branches++;let v=8n-4n*p.U*a+p.K*a*a+sign*8n*w,delta=v*v-p.e[6]*d*d;if(delta<=0n)continue;let sq=isqrt(delta);if(sq*sq!==delta)continue;Dsquares++;
let nc=d*(16n*v+p.q*d),nb=d*(64n*p.U*v+p.r*d),na=d*(p.K*v+4n*p.s*d);if(nc<=0n||nb<=0n||na<=0n||nc%(8n*delta)||nb%(64n*delta)||na%(4n*delta))continue;
let C=nc/(8n*delta),B=nb/(64n*delta),A=na/(4n*delta);if(C%a)continue;const sum=A-a,bc=C/a,disc=sum*sum-4n*bc;if(disc<0n)continue;const dsc=isqrt(disc);if(dsc*dsc!==disc||(sum-dsc)%2n)continue;
const b=(sum-dsc)/2n,c=sum-b;if(!(a<b&&b<c&&a*b+a*c+b*c===B))continue;let y=xs.map(x=>{const y2=(1n+a*x)*(1n+b*x)*(1n+c*x),z=isqrt(y2);if(z*z!==y2)throw Error("failed original");return String(z)});
found.push({abc:[a,b,c].map(String),x:xs.map(String),y});
    }
  }
  return {marks:row,maxSlope:bound,moduli,sievePass:pass,productSquares:roots,VBranches:branches,
          positiveSquareD:Dsquares,found};
}

function floorRat(num,den) {
  if(den<0n) return floorRat(-num,-den);
  return num>=0n ? num/den : -((-num+den-1n)/den);
}
function translations(plane) {
  const {l1,l2,l3}=plane;
  let centers=[];
  if(l1!==0n) {
    const discriminant=9n*l2*l2-12n*l1*l3;
    const root=discriminant>0n ? isqrt(discriminant) : 0n;
    centers=[floorRat(-3n*l2+root,6n*l1),floorRat(-3n*l2-root,6n*l1)];
  } else if(l2!==0n) {
    centers=[floorRat(-l3,3n*l2)];
  }
  const origins=new Set();
  for(const center of centers) for(let i=-2n;i<=2n;i++) {
    const h=center+i;
    if(h<1n) continue;
    const midpoint=3n*l1*h*h+3n*l2*h+l3;
    const linear=2n*l1*h+l2;
    const corner=[midpoint,midpoint+linear,midpoint+2n*linear+l1,midpoint+3n*linear+3n*l1];
    if(corner.some(n=>n<=0n)&&corner.some(n=>n>=0n)) origins.add(h);
  }
  return Array.from(origins);
}
function translatedShape(five, rowBudget=1000000) {
  if(five.length!==5 || five[0]!==0 || five.some((x,i)=>!Number.isInteger(x)||(i&&x<=five[i-1]))) throw Error("invalid offsets");
  const span=five[4], sum=five.reduce((a,b)=>a+b,0);
  const counts={shape:five,offsets:0,originCandidates:0,alreadyCovered:0,slopeCandidates:0,squareProducts:0,signedBranches:0,positiveSquareD:0,largestBound:0,oversize:[],found:[]};
  for(let t=span+1;5*t<sum+5120*(span+1);t++) {
    counts.offsets++;
    const offsets=[...five,t];
    const p=chart(offsets.map(BigInt));
    for(const h of translations(p)) {
      counts.originCandidates++;
      const row=offsets.map(x=>Number(BigInt(x)+h));
      if(row[4]<=25){counts.alreadyCovered++;continue}
      const cfg=chart(row.map(BigInt)); const max=Number(cfg.amax);
      counts.largestBound=Math.max(counts.largestBound,max);
      if(max>rowBudget){counts.oversize.push({row,max});continue}
      counts.slopeCandidates+=max;
      if(max===0)continue;
      const r=checkRow(row);
      counts.squareProducts+=r.productSquares; counts.signedBranches+=r.VBranches;
      counts.positiveSquareD+=r.positiveSquareD;counts.found.push(...r.found);
    }
  }
  return counts;
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(translatedShape(process.argv.slice(2).map(Number)),null,2));
