import { downward, forEachMiddleRow } from "./quartic-leading-8-12.mjs";

// Check a fixed normalized leading s3 with v5(s3)=0 in the |r4|=8 phase.
// node quartic-leading-suffix-sieve.mjs 32
const modulus = 1000;
const slots = 4; // 100 residue classes of odd multiples of five, packed as four 32-bit words
function residue(value) { return (value % modulus + modulus) % modulus; }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }

function signedSuffix(signed,start) {
  let absolute=0, place=1;
  for (let index=0; index<3; index++) {
    const next=residue(start+signed)%10, difference=next-start;
    signed=(signed-difference)/10;
    absolute+=Math.abs(difference)*place;
    place*=10;
    start=next;
  }
  return absolute;
}

function insert(table,word,rootClass) {
  table[slots*word+(rootClass>>5)] |= 1<<(rootClass&31);
}

function buildFilters() {
  const absolute=new Uint16Array(modulus*10);
  for (let signed=0;signed<modulus;signed++) for (let d=0;d<10;d++) {
    absolute[10*signed+d]=signedSuffix(signed,d);
  }
  const terminalWords=new Uint32Array(slots*modulus);
  for (let r=5;r<4*modulus;r+=10) {
    const n=(9-r*r)/8, a=residue(n)%10;
    insert(terminalWords,signedSuffix(n-a,a),((r%modulus)-5)/10);
  }
  const terminal=new Uint32Array(slots*modulus);
  for (let s0=0;s0<modulus;s0++) {
    const offset=slots*(5*s0*(s0+1)%modulus);
    terminal.set(terminalWords.subarray(offset,offset+slots),slots*s0);
  }
  function group(cache,key,coefficient,start) {
    if (cache.has(key)) return cache.get(key);
    const result=new Uint32Array(slots*modulus);
    for (let c=0;c<100;c++) {
      const offset=10*residue(coefficient(5+10*c));
      if (start===undefined) {
        for (let d=0;d<10;d++) insert(result,absolute[offset+d],c);
      } else {
        insert(result,absolute[offset+start],c);
      }
    }
    cache.set(key,result);
    return result;
  }
  return {terminal,group};
}

function decodeExact(e,d) {
  let output=0n, place=1n;
  while (e) {
    const next=(d+e%10n+10n)%10n, jump=next-d;
    e=(e-jump)/10n;
    output+=place*(jump<0n ? -jump : jump);
    place*=10n;
    d=next;
  }
  return [output,d];
}

function joinFullWords(row,s3,eta,s0,s1,stats,solutions) {
  const {s2,d3,d4,d5}=row, B4=5*(s2*s2+2*s1*s3);
  if (!Number.isSafeInteger(B4)) throw Error("group-four word above exact integer range");
  for (const [bottom,e4] of downward(B4,d5)) {
    if (bottom!==d4) continue;
    const r=(-e4-2*row.v*row.v)/(2*eta);
    if (!Number.isSafeInteger(r) || r<=0 || r%10!==5 || 6*r>=19*(2*s0+1)) continue;
    stats.upperSeamMatches++;
    const r0=BigInt(r), S0=BigInt(s0), Y=2n*S0+1n;
    const n=(9n-r0*r0)/8n, units=(n%10n+10n)%10n;
    const [B0,low]=decodeExact(n-units,units);
    if (B0!==5n*S0*(S0+1n)) continue;
    stats.squareTerminal++;
    const u=BigInt(eta*row.u), v=BigInt(eta*row.v);
    const [B1,d1]=decodeExact(-r0*u,low);
    if (B1!==5n*Y*BigInt(s1)) continue;
    stats.firstMatches++;
    const [B2,next]=decodeExact(-2n*u*u-r0*v,d1);
    if (B2===5n*(BigInt(s1)**2n+Y*BigInt(s2)) && next===BigInt(d3)) {
      stats.complete++;
      solutions.push({s0,s1,s2,s3,r0:r,u:Number(u),v:Number(v),g:2*eta});
    }
  }
}

function census(s3,topIndex) {
  if (!Number.isSafeInteger(s3) || s3<4 || s3>92 || s3%4!==0 || s3%5===0) {
    throw Error("expected a 5-unit multiple of four between 4 and 92");
  }
  const tops=downward(5*s3*s3,8).filter(([,e])=>e%40===0 && e%80!==0)
    .map(([lower,e])=>({lower,e,r2:-e/2}));
  const chosen=topIndex===undefined ? tops : tops.slice(topIndex,topIndex+1);
  if (topIndex!==undefined && chosen.length!==1) throw Error("invalid top-row index");
  const {terminal,group}=buildFilters();
  const cache1=new Map(),cache2=new Map(),cache4=new Map(),solutions=[];
  const stats={highRows:0,maxY:0,localRows:0,arithmeticCandidates:0,residueIterations:0,
    modularSurvivors:0,upperSeamMatches:0,squareTerminal:0,firstMatches:0,complete:0};
  forEachMiddleRow(s3,chosen,row=>{
    const {s2,u,v,d4,B3,ymax}=row;
    stats.highRows++;
    stats.maxY=Math.max(stats.maxY,ymax);
    // E3=-4uv has v2=2 and is divisible by 100; hence v2(B3)=2.
    if (s3%8===0 ? s2%4!==2 : s2%4!==0) return;
    const sum=(B3/5-s3)/2, common=gcd(s2,s3);
    if (!Number.isInteger(sum) || sum%common!==0) return;
    const basicStep=s3/common, step=basicStep%2===0 ? basicStep : 2*basicStep;
    let first=1;
    while (first<=step && (sum-first*s2)%s3!==0) first+=2;
    if (first>step) return;
    const count=Math.floor((Math.floor(sum/s2)-first)/step)+1;
    if (count<=0) return;
    const initialConstant=(sum-first*s2)/s3, constantStep=step*s2/s3;
    stats.localRows++; stats.arithmeticCandidates+=count;
    const um=residue(u), vm=residue(v), sm=s2%modulus;
    // Allow all lower starting digits in groups one and two.
    // Reflection exchanges the two signed orientations for group one.
    const group1=group(cache1,um,r=>-r*um);
    for (const eta of [-1,1]) {
      const group2=group(cache2,um+modulus*(vm+modulus*(eta+1)),r=>-2*um*um-eta*r*vm);
      const group4=group(cache4,vm+modulus*(d4+10*(eta+1)),r=>-2*vm*vm-2*eta*r,d4);
      const periods=Math.min(modulus,count);
      let constant=residue(initialConstant), linear=first;
      for (let z=0; z<periods; z++,linear=(linear+step)%modulus,constant=residue(constant-constantStep)) {
        stats.residueIterations++;
        const offset0=slots*constant;
        if (!(terminal[offset0]|terminal[offset0+1]|terminal[offset0+2]|terminal[offset0+3])) continue;
        const y=2*constant+1, offset1=slots*(5*y*linear%modulus);
        const offset2=slots*(5*(linear*linear+y*sm)%modulus);
        const offset4=slots*(5*(sm*sm+2*s3*linear)%modulus);
        let possible=0;
        for (let i=0;i<slots;i++) {
          possible |= terminal[offset0+i]&group1[offset1+i]&group2[offset2+i]&group4[offset4+i];
        }
        if (!possible) continue;
        for (let j=z;j<count;j+=modulus) {
          stats.modularSurvivors++;
          joinFullWords(row,s3,eta,initialConstant-j*constantStep,first+j*step,stats,solutions);
        }
      }
    }
  });
  return {s3,topIndex:topIndex??null,tops:chosen,stats,solutions};
}

const terms=process.argv.slice(2).map(Number);
console.log(JSON.stringify(census(terms[0]??32,terms[1])));
