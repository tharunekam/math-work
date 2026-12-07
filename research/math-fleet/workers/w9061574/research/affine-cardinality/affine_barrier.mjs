// Exact finite checks for all-period cardinality bounds on Erdos 203 prime covers.
// Run with Node 18+ as: node affine_barrier.mjs
const SCALE = 1000000000;
const CORE = [5, 7, 11, 13, 17, 19];
function gcd(x, y) {
  while (y) [x, y] = [y, x % y];
  return x < 0 ? -x : x;
}
function mod(x, d) { return (x % d + d) % d; }
function primeFactors(n) {
  const result = [];
  for (let d = 2; d * d <= n; d++) {
    if (n % d !== 0) continue;
    result.push(d);
    while (n % d === 0) n /= d;
  }
  if (n > 1) result.push(n);
  return result;
}
function isPrime(n) { return n >= 2 && primeFactors(n)[0] === n; }
function inv(x, n) {
  if (n === 1) return 0;
  let a = mod(x, n), b = n, u = 1, v = 0;
  while (b) {
    const q = Math.floor(a / b);
    [a, b] = [b, a % b];
    [u, v] = [v, u - q * v];
  }
  if (a !== 1) throw Error("nonunit inverse");
  return mod(u, n);
}
function ceilUnits(n, d) {
  if (d <= 0n || n < 0n) throw Error("invalid nonnegative ratio");
  const z = Number((BigInt(SCALE) * n + d - 1n) / d);
  if (!Number.isSafeInteger(z)) throw Error("integer overflow");
  return z;
}
function powerMod(x, k, p) {
  let y = 1n;
  for (; k; k = Math.floor(k / 2)) {
    if (k % 2) y = y * x % p;
    x = x * x % p;
  }
  return y;
}
function imageCharacter(q, e) {
  const p = BigInt(q);
  for (let i = 0; i < e; i++) {
    const g = 2n * powerMod(3n, i, p) % p;
    let x = 1n, a = -1, b = -1, size = 0;
    do {
      if (x === 2n) a = size;
      if (x === 3n) b = size;
      x = x * g % p;
      size++;
    } while (x !== 1n && size < e);
    if (size === e && x === 1n && a >= 0 && b >= 0 && gcd(gcd(a, b), e) === 1)
      return {p:q, e, a, b};
  }
  throw Error("character not found for " + q);
}
function census(limit) {
  const all = [0n], rows = [];
  let pow2 = 1n, pow3 = 1n;
  for (let e = 1; e <= limit; e++) {
    pow2 *= 2n;
    pow3 *= 3n;
    const common = gcd(pow2 - 1n, pow3 - 1n);
    all.push(common);
    let fresh = common;
    for (const t of primeFactors(e)) {
      let g;
      while ((g = gcd(fresh, all[e / t])) > 1n) fresh /= g;
    }
    const step = BigInt(e);
    for (let p = step + 1n; p * p <= fresh; p += step) {
      if (fresh % p !== 0n) continue;
      if (p > BigInt(Number.MAX_SAFE_INTEGER) || !isPrime(Number(p))) throw Error("factor check");
      rows.push(imageCharacter(Number(p), e));
      while (fresh % p === 0n) fresh /= p;
    }
    if (fresh > 1n) {
      if (fresh > BigInt(Number.MAX_SAFE_INTEGER) || !isPrime(Number(fresh))) throw Error("residual factor");
      rows.push(imageCharacter(Number(fresh), e));
    }
  }
  return rows;
}
// The homogeneous lattice has basis (h,0), (v,w). Its image under the
// next character is the subgroup d Z/e. Intersecting its kernel retains
// the same triangular basis shape.
function refine([h,v,w], {e,a,b}) {
  const A = a*h, B = a*v+b*w, s = gcd(A,e), d = gcd(B,s);
  const X = e/s, Y = s/d, shift = mod(inv(A/s,X) * (-B*Y/s), X);
  return {d, base:[h*X, mod(h*shift+v*Y,h*X), w*Y]};
}
function residues(h, w, a, b, d) {
  const arr = new Uint16Array(h*w);
  for (let k=0; k<h; k++) for (let l=0; l<w; l++) arr[k*w+l] = (a*k+b*l)%d;
  return arr;
}
function powers(e) {
  const out = [];
  for (const q of primeFactors(e)) {
    for (let m=q; e % m === 0; m*=q) out.push([m,q]);
  }
  return out;
}
// A low-capacity row, a conditioned-away row, and any unlisted high-order
// row may each be replaced by a placeholder of weight 'unknown'. Allow
// infinitely many placeholders with arbitrary divisibility properties.
function capacityAtSize(sorted, unknown, n, target=SCALE, hybrid=false) {
  let rows = sorted.filter(r => r.units > unknown);
  const groups = new Map(rows.flatMap(r=>r.groups));
  const best = (list,k) => {
    let total = k*unknown;
    for (let j=0; j<Math.min(k,list.length); j++) total += list[j].units-unknown;
    return total;
  };
  const removed = [];
  for (;;) {
    const top = best(rows,n);
    if (top < target) return {excluded:true, top, removed};
    let changed = false;
    for (const [m,q] of groups) {
      if (hybrid && q===2) continue;
      const eligible = rows.filter(r=>r.e % m === 0);
      if (eligible.length === 0) continue;
      const used = new Set(eligible.slice(0,q));
      const cap = q>n ? 0 : best(eligible,q) + best(rows.filter(r=>!used.has(r)),n-q);
      if (cap < target) {
        rows = rows.filter(r=>r.e % m !== 0);
        removed.push(m);
        changed = true;
      }
    }
    if (!changed) return {excluded:false, top, removed};
  }
}
// For the power-assisted problem, an arbitrary translate of one bad point
// modulo m is allowed. Count its worst conditional probability, including
// the residual lattice inside each core cell.
function hybridTarget(cells,h,v,w,outer) {
  // Modulo 60, translate (2,0) mod 4 and (0,0) mod 3 and 5 to a
  // common reference point (30,0). Core-phase normalization translates
  // the reference point, so maximize over all its possible positions.
  const offsets=new Set();
  for (let i=0; i<60; i++) for (let j=0; j<60; j++)
    offsets.add(mod(h*i+v*j,60)*60+mod(w*j,60));
  const detailed=new Int32Array(3600);
  for (const cell of cells) {
    const x=Math.floor(cell/w)%60, y=cell%w%60;
    for (const d of offsets) 
      detailed[mod(x+Math.floor(d/60),60)*60+mod(y+d%60,60)]++;
  }
  const fields=[3,4,5,12,15,20,60];
  const tables=fields.map(m=>{
    const count=new Int32Array(m*m);
    for(let i=0;i<3600;i++) count[(Math.floor(i/60)%m)*m+(i%60)%m]+=detailed[i];
    return count;
  });
  let bad=0;
  for (let i=0; i<60; i++) for (let j=0; j<60; j++) {
    const n=fields.map((m,a)=>tables[a][(i%m)*m+j%m]);
    bad=Math.max(bad,n[0]+n[1]+n[2]-n[3]-n[4]-n[5]+n[6]);
  }
  let tail=0;
  for (let q=7; q<=101; q+=2) {
    if (isPrime(q)) tail+=ceilUnits(1n, BigInt(q*(outer.has(q)?q-1:q)));
  }
  // For odd 2j+1 >= 103, 1/[2j(2j+1)] < 1/[4j(j-1)].
  tail+=ceilUnits(1n,200n);
  const total=cells.length*offsets.size;
  return Number(BigInt(total-bad)*BigInt(SCALE-tail)/BigInt(total));
}
// For D=3,7,35 the algebraic grid is one point modulo each odd prime
// divisor of D. There is no Sophie Germain case. The index-7 projection
// is independent of the conditioned set whenever its period is coprime to 7.
function oddDegreeTarget(cells, h, v, w, outer, degree) {
  if (![3, 7, 35].includes(degree)) throw Error("unsupported odd degree");
  if (h*w % 7 === 0 || outer.has(7)) throw Error("7-grid is not independent");
  const scale = BigInt(SCALE);
  if (degree === 7) return Number(scale * 48n / 49n);
  const q = degree === 3 ? 3 : 5;
  if (outer.has(q)) throw Error("small grid intersects an outer condition");
  const offsets = new Set();
  for (let i = 0; i < q; i++) for (let j = 0; j < q; j++)
    offsets.add(mod(h*i+v*j,q)*q+mod(w*j,q));
  const count = new Int32Array(q*q);
  for (const cell of cells) {
    const k = Math.floor(cell/w), l = cell%w;
    for (const t of offsets)
      count[mod(k+Math.floor(t/q),q)*q+mod(l+t%q,q)]++;
  }
  const total = BigInt(cells.length * offsets.size);
  const left = total - BigInt(Math.max(...count));
  return degree === 35 ? Number(scale*left*48n/(total*49n))
    : Number(scale*left/total);
}

function audit(limit, n, coreIds=CORE, hybrid=false, rows=census(limit), degree=null) {
  const core = coreIds.map(p=>rows.find(r=>r.p===p));
  if (core.some(r=>!r)) throw Error("missing core prime");
  let H=[1,0,1], periods=[], orbits=1;
  for (const row of core) {
    const obj=refine(H,row);
    H=obj.base; periods.push(obj.d); orbits*=obj.d;
  }
  const [h,v,w]=H, I=h*w;
  const ext = [...new Map(rows.filter(r=>isPrime(r.e) && !core.some(z=>z.e % r.e === 0)).map(r=>[r.e,r])).values()];
  if (new Set(ext.map(r=>r.e)).size !== ext.length) throw Error("repeated extension index");
  let outerNum=1n, outerDen=1n;
  for (const {e} of ext) { outerNum*=BigInt(e-1); outerDen*=BigInt(e); }
  const conditioned = new Set([...core,...ext].map(r=>r.p));
  const classifiers = new Map(), parts=[], digits=[];
  const features = rows.filter(r=>!conditioned.has(r.p)).map(row=>{
    const {e,a,b}=row, d=gcd(gcd(a*h,a*v+b*w),e);
    const key=[d,a%d,b%d].join(",");
    if (!classifiers.has(key)) {
      classifiers.set(key,parts.length);
      parts.push(residues(h,w,a%d,b%d,d));
      digits.push(d);
    }
    let num=BigInt(d), den=BigInt(e);
    for (const part of ext) {
      const q=part.e;
      if (e%q===0 && (a*part.b-b*part.a)%q===0) {
        num*=BigInt(q); den*=BigInt(q-1);
      }
    }
    return {e,key:classifiers.get(key),num,den,groups:powers(e)};
  });
  if (hybrid && primeFactors(h*w).some(p=>![2,3,5].includes(p))) throw Error("unexpected core prime");
  const outerOrders=new Set(ext.map(r=>r.e));
  const coreRows=core.map(r=>residues(h,w,r.a,r.b,r.e));
  let maxMargin=-Infinity, minTarget=SCALE;
  let maxTop=0, worstPhase, successes=0, minSurvivors=I, maxSurvivors=0;
  for (let orbit=0; orbit<orbits; orbit++) {
    let s=orbit;
    const phases=periods.map(d=>{const z=s%d; s=Math.floor(s/d); return z;});
    const cells=[];
    for (let i=0; i<I; i++) if(coreRows.every((row,j)=>row[i]!==phases[j])) cells.push(i);
    const count=cells.length;
    if (count===0) throw Error("conditioning set empty");
    minSurvivors=Math.min(minSurvivors,count); maxSurvivors=Math.max(maxSurvivors,count);
    const maxCount=parts.map((table,j)=>{
      const bin=new Int32Array(digits[j]);
      let high=0;
      for (const i of cells) {const v=++bin[table[i]]; if(v>high) high=v;}
      return high;
    });
    const cap=features.map(f=>({
      e:f.e,groups:f.groups,
      units:ceilUnits(BigInt(maxCount[f.key])*f.num,BigInt(count)*f.den)
    })).sort((a,b)=>b.units-a.units);
    const unknown=ceilUnits(BigInt(I)*outerDen,BigInt(count*(limit+1))*outerNum);
    const target=degree===null ? (hybrid?hybridTarget(cells,h,v,w,outerOrders):SCALE)
      : oddDegreeTarget(cells,h,v,w,outerOrders,degree);
    minTarget=Math.min(minTarget,target);
    const result=capacityAtSize(cap,unknown,n,target,hybrid);
    maxMargin=Math.max(maxMargin,result.top-target);
    if (result.excluded) successes++;
    if (result.top>maxTop) {maxTop=result.top; worstPhase=phases;}
  }
  return {
    limit, hybrid:hybrid || degree!==null, ...(degree===null ? {} : {fixedDegree:degree}), smallestTargetUnits:minTarget, largestDifferenceFromTarget:maxMargin, censusPrimeCount:rows.length, maximumCensusPrime:Math.max(...rows.map(r=>r.p)),
    core:coreIds, extensionPrimes:ext.map(r=>r.p), lattice:H, orbitRadices:periods,
    orbitCount:orbits,minCoreSurvivors:minSurvivors,maxCoreSurvivors:maxSurvivors,
    excludedOrbits:successes,cardinalityTested:n,denominator:SCALE,
    largestFinalUpperBoundUnits:maxTop,worstPhase,
    verdict:successes===orbits ? "EXCLUDED" : "INCONCLUSIVE"
  };
}
// Independent numerical checks use multiplicative orders of individual
// primes and direct residue enumeration, separate from the quotient counts.
function crossChecks(rows, limit) {
  const primeLimit=200000;
  const composite=new Uint8Array(primeLimit+1);
  for (let p=2; p*p<=primeLimit; p++) if (!composite[p])
    for (let j=p*p; j<=primeLimit; j+=p) composite[j]=1;
  const lookup=new Map(rows.map(row=>[row.p,row.e]));
  let tested=0, matched=0;
  for (let p=5; p<=primeLimit; p++) {
    if (composite[p]) continue;
    tested++;
    const factors=primeFactors(p-1), P=BigInt(p);
    const orders=[2n,3n].map(g=>{
      let e=p-1;
      for (const r of factors)
        while (e%r===0 && powerMod(g,e/r,P)===1n) e/=r;
      return e;
    });
    const e=orders[0]/gcd(...orders)*orders[1];
    if (e<=limit) {
      if (lookup.get(p)!==e) throw Error("independent census omission");
      matched++;
    } else if (lookup.has(p)) throw Error("independent census false positive");
  }
  const M=660, phases=new Map([[5,2],[7,4],[11,3],[13,7],[23,5]]);
  const core=[5,7,11,13].map(p=>rows.find(r=>r.p===p));
  const ext=rows.find(r=>r.p===23), candidates=[61,67].map(p=>rows.find(r=>r.p===p));
  const direct=[...core,ext,...candidates].map(r=>{
    const x=new Uint16Array(M),y=new Uint16Array(M);
    x[0]=y[0]=1;
    for (let i=1;i<M;i++) {x[i]=2*x[i-1]%r.p; y[i]=3*y[i-1]%r.p;}
    return {...r,x,y};
  });
  const required=direct.slice(0,5), target=direct.slice(5);
  const hist=target.map(r=>new Int32Array(r.p));
  let survivors=0;
  for (let k=0;k<M;k++) for (let l=0;l<M;l++) {
    if (!required.every(r=>r.x[k]*r.y[l]%r.p!==r.x[phases.get(r.p)])) continue;
    survivors++;
    target.forEach((r,i)=>hist[i][r.x[k]*r.y[l]%r.p]++);
  }
  const small=[];
  for (let k=0;k<60;k++) for (let l=0;l<60;l++)
    if (core.every(r=>(r.a*k+r.b*l-r.a*phases.get(r.p))%r.e!==0)) small.push([k,l]);
  const directChecks=candidates.map((r,i)=>{
    const d=gcd(r.e,60), counts=new Int32Array(d);
    for (const [k,l] of small) counts[(r.a*k+r.b*l)%d]++;
    const dep=(r.e%11===0 && (r.a*ext.b-r.b*ext.a)%11===0);
    const num=Math.max(...counts)*d*(dep?11:1), den=r.e*small.length*(dep?10:1);
    const actual=Math.max(...hist[i]);
    if (actual*den!==survivors*num) throw Error("independent torus disagreement");
    return {prime:r.p,largestFiber:actual,numerator:num,denominator:den};
  });
  return {primeLimit,primesTested:tested,lowImagePrimesMatched:matched,
    side:M,enumeratedPairs:M*M,survivors,directChecks};
}
const limit=4000;
const censusRows=census(limit);
const result=process.argv.includes('--odd-degrees') ?
  Object.fromEntries([[3,90],[7,135],[35,120]].map(([degree,n])=>
    [degree, audit(limit,n,CORE,false,censusRows,degree)])) : {
  pure:audit(limit,144,CORE,false,censusRows),
  hybrid:audit(limit,45,CORE,true,censusRows),
  crossChecks:crossChecks(censusRows,limit)
};
console.log(JSON.stringify(result,null,2));
if (Object.values(result).some(r=>r.verdict && r.verdict!=="EXCLUDED")) process.exitCode=1;
