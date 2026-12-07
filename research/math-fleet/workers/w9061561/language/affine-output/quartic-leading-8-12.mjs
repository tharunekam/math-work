import { fileURLToPath } from "node:url";
import { resolve } from "node:path";

// node quartic-leading-8-12.mjs [8|12]
// All positive leading-boundary paths are generated; both signs of r4 are checked.
function downward(word, top) {
  let states = [[top,0]];
  for (const char of String(word)) {
    const step = Number(char), next = [];
    for (const [digit, signed] of states) {
      const successors = step ? [digit-step,digit+step] : [digit];
      for (const lower of successors) if (lower>=0 && lower<10) {
        next.push([lower,10*signed+digit-lower]);
      }
    }
    states = next;
  }
  return states;
}
function decode(e,digit) {
  let word=0, place=1;
  while (e) {
    const next=((digit+e)%10+10)%10, jump=next-digit;
    e=(e-jump)/10;
    word += Math.abs(jump)*place;
    digit=next;
    place*=10;
  }
  if (!Number.isSafeInteger(word)) throw Error('unsafe word');
  return [word,digit];
}
function topCandidates(s3) {
  const top=[];
  for (const [digit,magnitudes] of [[2,[4,40,400,4000]],[5,[20,200,2000]],[8,[8,80,800,8000]]]) {
    for (const [lower,e] of downward(5*s3*s3,digit)) for (const r4 of magnitudes) {
      if ((-4*e)%(20*r4)===0) top.push({r4,r2:-4*e/r4,lower,e});
    }
  }
  // |r4|=4 is already excluded by the mod-20 argument in the accompanying proof.
  // For r4=±8 the row-four divisibility test forces v=r2/4 odd.
  const valid=top.filter(t => t.r4!==4 && Math.abs(t.r2/4)%2===1);
  if (valid.some(t => t.r4!==8)) throw Error('unexpected normalized phase');
  return {top,valid};
}
function forEachMiddleRow(s3,tops,visit,primitive = false) {
  for (const top of tops) {
    const v=top.r2/4;
    // In the magnitude-eight phase the stripped third group determines s2 modulo four.
    // The stripped fifth group forces 5 not to divide s2 (CUBIC_COEFFICIENT_VALUATIONS.md).
    const first = primitive && s3%8!==0 ? 4 : 2;
    const increment = primitive ? 4 : 2;
    for (let s2=first;s2<=115*Math.abs(top.r2);s2+=increment) {
      if (primitive && s2%5===0) continue;
      for (const [d5,e5] of downward(10*s2*s3,top.lower)) {
        if (e5%8!==0) continue;
        const u=-e5/8;
        if (u%2===0 || u%5!==0) continue;
        for (let d3=0;d3<10;d3++) {
          // u and v are multiples of five. The two low jumps of E3 vanish identically.
          const reducedSigned=-(u/5)*(v/5);
          if (!Number.isSafeInteger(reducedSigned)) throw Error('unsafe reduced signed group three');
          const [hundreds,d4]=decode(reducedSigned,d3);
          const B3Fifth=20*hundreds;
          if (!Number.isSafeInteger(B3Fifth)) throw Error('unsafe reduced unsigned group three');
          const left=3*(s3/4)*s2*s2, right=570*(s3/4)*(v/5)**2+361*hundreds;
          if (Number.isSafeInteger(left) && Number.isSafeInteger(right)) {
            if (left>right) continue;
          } else {
            const largeBound=570n*BigInt(s3/4)*BigInt(v/5)**2n+361n*BigInt(hundreds);
            if (3n*BigInt(s3/4)*BigInt(s2)**2n>largeBound) continue;
          }
          const ymax=Math.floor((B3Fifth-2*s2)/s3);
          if (ymax<1) continue;
          const full=100*hundreds;
          const B3=Number.isSafeInteger(full) ? full : undefined;
          visit({u,v,s2,d3,d4,d5,B3,B3Fifth,ymax});
        }
      }
    }
  }
}
function highAndMiddle(s3,tops) {
  const rows=[];
  let maxY=0;
  forEachMiddleRow(s3,tops,row => { rows.push(row); maxY=Math.max(maxY,row.ymax); });
  return {rows,maxY};
}
function terminalRows(maxR,maxS) {
  // Split the unsigned decimal word into two exact Number limbs at 10^7.
  // An integer-square test checks its discriminant with BigInt arithmetic.
  const radix=10000000, mod=262080, squares=new Uint8Array(mod);
  for (let i=0;i<mod;i++) squares[(i*i)%mod]=1;
  const roots=[];
  for (let r=5;r<=maxR;r+=10) {
    const w=(r-1)/2, product=w*(w+1);
    if (!Number.isSafeInteger(product)) throw Error('unsafe terminal root');
    const n=1-product/2, a=(n%10+10)%10;
    let e=n-a, digit=a, lo=0, hi=0, pos=0, place=1;
    while (e) {
      const next=((digit+e)%10+10)%10, delta=next-digit;
      e=(e-delta)/10;
      if (pos<7) lo+=Math.abs(delta)*place; else hi+=Math.abs(delta)*place;
      digit=next;
      pos++;
      place=pos===7 ? 1 : 10*place;
    }
    if (!Number.isSafeInteger(lo) || !Number.isSafeInteger(hi)) throw Error('unsafe limb');
    if (lo%5!==0) continue;
    const residue=(1+4*(lo/5+((radix/5)%mod)*(hi%mod)))%mod;
    if (!squares[residue]) continue;
    const B=BigInt(hi)*BigInt(radix)+BigInt(lo), disc=1n+4n*B/5n;
    let j=BigInt(Math.floor(Math.sqrt(Number(disc))));
    while (j*j>disc) j--;
    while ((j+1n)*(j+1n)<=disc) j++;
    if (j*j!==disc || j%2n!==1n) continue;
    const s0=Number((j-1n)/2n);
    if (s0<=maxS) roots.push({r0:r,s0,low:digit});
  }
  return roots;
}
function census(s3) {
  if (s3!==8 && s3!==12) throw Error('only normalized leading 8 and 12 are supported');
  const {top,valid}=topCandidates(s3), {rows,maxY}=highAndMiddle(s3,valid);
  const maxR=Math.ceil(19*maxY/6), maxS=Math.floor((maxY-1)/2);
  const roots=terminalRows(maxR,maxS);
  const stats={candidatePairs:0,linearSolutions:0,signedCases:0,rowOne:0,rowTwo:0,complete:0};
  for (const row of rows) for (const {r0:r,s0,low} of roots) {
    const y=2*s0+1;
    if (y>row.ymax) continue;
    stats.candidatePairs++;
    const numerator=row.B3/5-y*s3, denominator=2*row.s2;
    if (numerator<=0 || numerator%denominator!==0) continue;
    const s1=numerator/denominator;
    stats.linearSolutions++;
    for (const eta of [-1,1]) {
      stats.signedCases++;
      const u=eta*row.u, v=eta*row.v;
      const [B1,d1]=decode(-r*u,low);
      if (B1!==5*y*s1) continue;
      stats.rowOne++;
      const [B2,d3]=decode(-2*u*u-r*v,d1);
      if (B2!==5*(s1*s1+y*row.s2) || d3!==row.d3) continue;
      stats.rowTwo++;
      const [B4,d5]=decode(-2*v*v-r*eta*2,row.d4);
      if (B4===5*(row.s2*row.s2+2*s1*s3) && d5===row.d5) stats.complete++;
    }
  }
  return {s3,top,valid,highMiddleRows:rows.length,maxY,maxR,maxS,roots,stats};
}
function main(args) {
if (args[0] === '--top-through-31' || args[0] === '--top-through') {
  const limit=args[0] === '--top-through-31' ? 31 : Number(args[1]);
  if (!Number.isSafeInteger(limit) || limit<1 || limit>10000) throw Error('expected a bound from 1 to 10000');
  const rows=[];
  for (let s3=1;s3<=limit;s3++) for (const [r4,top] of [[8,8],[400,2],[8000,8]]) {
    for (const [lower,e] of downward(5*s3*s3,top)) {
      if ((-4*e)%(20*r4)!==0) continue;
      const r2=-4*e/r4;
      rows.push({s3,r4,r2,lower,e,correctParity:
        Math.abs(r2/4)%2===(r4===8 ? 1 : 0)});
    }
  }
  console.log(JSON.stringify(rows));
} else {
  const s3=Number(args[0] ?? 8);
  console.log(JSON.stringify(census(s3)));
}
}

export { downward, forEachMiddleRow };
if (process.argv[1] && fileURLToPath(import.meta.url) === resolve(process.argv[1])) main(process.argv.slice(2));
