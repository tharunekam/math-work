import { readFileSync } from 'node:fs';

function auditUniversal(classes, seed, modulus) {
  function check(claim, message) { if (!claim) throw new Error(message); }
  function gcd(x,y) { while (y) [x,y]=[y,x%y]; return x; }
  function pow(x,n,m) {
    let y=1n;
    for (;n;n/=2n) {
      if (n%2n) y=y*x%m;
      x=x*x%m;
    }
    return y;
  }
  function inverse(a,m) {
    let b=m, u=1, v=0;
    while (b) {
      const q=Math.floor(a/b);
      [a,b]=[b,a%b];
      [u,v]=[v,u-q*v];
    }
    check(a===1,"noninvertible residue");
    return ((u%m)+m)%m;
  }
  let nodes=0, depth=0;
  function cover(rows,level=0) {
    nodes++; depth=Math.max(depth,level);
    if (rows.some(([,e])=>e===1)) return true;
    if (!rows.length) return false;
    const candidates=[2,3,5,7,11,13,17,19];
    const weights=candidates.map(q=>rows.reduce((s,[,e])=>s+(e%q===0?1/e:0),0));
    const high=Math.max(...weights);
    check(high>0,"no branch divisor");
    const q=candidates[weights.indexOf(high)];
    for (let j=0;j<q;j++) {
      const next=[];
      for (const [a,e] of rows) {
        if (e%q===0) {
          if (a%q===j) next.push([(a-j)/q,e/q]);
        } else {
          const r=((a-j)*inverse(q,e))%e;
          next.push([(r+e)%e,e]);
        }
      }
      if (!cover(next,level+1)) return false;
    }
    return true;
  }
  let product=1n, direct=0, existence=0, old=0;
  const rows=[];
  for (const [mode,a,e,ds] of classes) {
    const d=BigInt(ds);
    check(Number.isSafeInteger(a) && Number.isSafeInteger(e) && e>0 && a>=0 && a<e,
      "invalid residue");
    check(d>1n && gcd(d,42n)===1n,"nonunit denominator");
    check(pow(2n,BigInt(e),d)===1n,"incorrect 2-period at "+e);
    if (mode==="old") {
      check(modulus%d===0n,"old divisor missing from modulus");
      const residue=pow(seed,7n,d)*pow(3n,49n,d)*pow(2n,BigInt(a),d);
      check((residue+1n)%d===0n,"old divisor incompatible");
      old++;
    } else {
      check(e%7!==0,"fresh 2-period divisible by 7");
      check(gcd(product*modulus,d)===1n,"fresh moduli overlap");
      product*=d;
    }
    if (mode==="factor") {
      check(d%7n!==1n,"no guaranteed 7-free prime factor");
      existence++;
    } else {
      check(mode==="old"||mode==="direct","unknown row type");
      let t=d-1n;
      while (t%7n===0n) t/=7n;
      check(pow(3n,t,d)===1n,"incorrect 7-free 3-period");
      if (mode==="direct") direct++;
    }
    rows.push([a,e]);
  }
  check(cover(rows),"uncovered integer");
  return {rows:classes.length,oldDivisors:old,freshExplicitPeriods:direct,
    freshCofactorArguments:existence, coveringNodes:nodes, maxDepth:depth,
    orders:new Set(rows.map(r=>r[1])).size, maximumOrder:Math.max(...rows.map(r=>r[1])),
    baseL:49, multiplierDegree:7, arbitraryPrescribedL:true, rootSolved:false};
}

const read = path => JSON.parse(readFileSync(new URL(path,import.meta.url),'utf8'));
const old=read('../fifth-cover/c4-verified.json');
console.log(JSON.stringify(auditUniversal(read('./universal-classes.json'),
  BigInt(old.seed), BigInt(old.modulus)), null, 2));
