"use strict";

function factorCurves(n, firstSeed, lastSeed, b1, b2) {
  const gcd = (a,b) => { while (b) [a,b] = [b,a%b]; return a < 0n ? -a : a; };
  const mod = x => (x % n + n) % n;
  function invert(x) {
    let a = n, b = mod(x), u = 0n, v = 1n;
    while (b) {
      const q = a / b;
      [a,b] = [b,a-q*b];
      [u,v] = [v,u-q*v];
    }
    return {gcd:a, inverse:mod(u)};
  }
  const composite = new Uint8Array(b2+1), powers = [], groups = new Map();
  const D = 210;
  for (let p = 2; p <= b2; p++) {
    if (composite[p]) continue;
    for (let m = p*p; m <= b2; m+=p) composite[m] = 1;
    if (p <= b1) {
      let k = p;
      while (k*p <= b1) k *= p;
      powers.push(k);
    } else {
      const giant = Math.round(p/D), baby = Math.abs(p-giant*D);
      if (!groups.has(giant)) groups.set(giant,new Set());
      groups.get(giant).add(baby);
    }
  }
  const hits = [], badSeeds = [];
  for (let seed = firstSeed; seed < lastSeed; seed++) {
    const s=BigInt(seed), u=mod(s*s-5n), v=4n*s, x=mod(u**3n), z=mod(v**3n);
    const inverse=invert(16n*x*v);
    if (inverse.gcd !== 1n) {
      if (inverse.gcd!==n) hits.push({seed,stage:0,factor:String(inverse.gcd)});
      else badSeeds.push(seed);
      if (hits.length) break;
      continue;
    }
    const a24=mod((v-u)**3n * (3n*u+v) * inverse.inverse);
    function twice([x,z]) {
      const xz = mod((x+z)**2n), diff = mod((x-z)**2n), e=mod(xz-diff);
      return [mod(xz*diff),mod(e*mod(diff+a24*e))];
    }
    function add([x,z],[y,w],[dx,dz]) {
      const a=mod((y-w)*(x+z)), b=mod((y+w)*(x-z));
      return [mod(dz*mod((a+b)**2n)),mod(dx*mod((a-b)**2n))];
    }
    function times(p,k) {
      if (k === 0) return [1n,0n];
      let left=p, right=twice(p);
      for (const bit of k.toString(2).slice(1)) {
        if (bit==="1") {left=add(left,right,p);right=twice(right);}
        else {right=add(left,right,p);left=twice(left);}
      }
      return left;
    }
    let point=[x,z], killed=false;
    for (let i=0;i<powers.length;i++) {
      point=times(point,powers[i]);
      if (i%256!==255 && i!==powers.length-1) continue;
      const g=gcd(point[1],n);
      if (g!==1n) {
        if (g!==n) hits.push({seed,stage:1,factor:String(g)});
        else badSeeds.push(seed);
        killed=true;
        break;
      }
    }
    if (hits.length) break;
    if (killed || !groups.size) continue;
    const babies=[null,point,twice(point)];
    for (let j=3;j<=D/2;j++) babies.push(add(babies[j-1],point,babies[j-2]));
    const step=times(point,D);
    let prior=-1, past=null, current=null, accumulator=1n, pending=[];
    function flush() {
      const g=gcd(accumulator,n);
      if (g!==1n) {
        if (g!==n) hits.push({seed,stage:2,factor:String(g)});
        else for (const piece of pending) {
          const h=gcd(piece,n);
          if (h>1n && h<n) {hits.push({seed,stage:2,factor:String(h)});break;}
        }
      }
      accumulator=1n;pending=[];
    }
    for (const [i,residues] of groups) {
      if (i===2 && prior===1) {
        [past,current]=[current,twice(current)];
      } else if (i===prior+1 && prior>=2) {
        [past,current]=[current,add(current,step,past)];
      } else {
        past=times(step,Math.max(0,i-1));current=times(step,i);
      }
      prior=i;
      for (const j of residues) {
        if (j===0) continue;
        const baby=babies[j], delta=mod(current[0]*baby[1]-current[1]*baby[0]);
        pending.push(delta);accumulator=mod(accumulator*delta);
        if (pending.length===512) flush();
        if (hits.length) break;
      }
      if (hits.length) break;
    }
    if (!hits.length && pending.length) flush();
    if (hits.length) break;
  }
  for (const item of hits) { const h=BigInt(item.factor);if(h<=1n||h>=n||n%h)throw Error("bad divisor"); }
  return {firstSeed,lastSeed,b1,b2,hits,badSeeds};
}

if (require.main===module) {
 const [selector,...limits]=process.argv.slice(2);
 const [lo,hi,b1,b2]=limits.map(Number);
 if(!["13313","39937","C"].includes(selector)||![lo,hi,b1,b2].every(Number.isSafeInteger)||lo<6||lo>=hi||b1<2||b2<b1)
   throw Error("usage: node factor-fixed-layers.cjs 13313|39937|C firstSeed endSeed B1 B2");
 const n=selector==="C"?(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n):(BigInt(selector)**64n+1n)/2n;
 console.log(JSON.stringify(factorCurves(n,lo,hi,b1,b2)));
}
module.exports={factorCurves};
