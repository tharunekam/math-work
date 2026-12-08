import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { verifyGraph } from "../../bounded-nine-model.mjs";
import { verifyOrderedTemplate } from "../../ordered-endpoints/ordered-endpoints.mjs";

function insist(ok,message) {
  if (!ok) throw new Error(message);
}

function readJSON(path) {
  return JSON.parse(readFileSync(new URL(path,import.meta.url),"utf8"));
}

function factorTables(maximum) {
  const smallest=new Uint32Array(maximum+1);
  for (let p=2; p<=maximum; p++) {
    if (smallest[p]) continue;
    for (let n=p; n<=maximum; n+=p) {
      if (!smallest[n]) smallest[n]=p;
    }
  }
  const previousPrime=new Uint32Array(maximum+1);
  for (let n=2; n<=maximum; n++) previousPrime[n]=smallest[n]===n?n:previousPrime[n-1];
  const cached=new Map();
  function divisors(n) {
    if (cached.has(n)) return cached.get(n);
    const values=[1];
    let left=n;
    while (left>1) {
      const p=smallest[left], count=values.length;
      for (let power=p; left%p===0; power*=p) {
        for (let i=0; i<count; i++) values.push(values[i]*power);
        left/=p;
      }
    }
    values.sort((a,b)=>a-b);
    cached.set(n,values);
    return values;
  }
  return {divisors,previousPrime};
}

function greatestAtMost(values,n) {
  let left=0, right=values.length;
  while (left+1<right) {
    const middle=Math.floor((left+right)/2);
    if (values[middle]<=n) left=middle;
    else right=middle;
  }
  return values[left];
}

// For a common target interval [z+2,end], retain the greatest admissible gap
// at every residue. Different anchors may use different prime field orders.
function gapTables(end,z,tables) {
  const first=12, step=end-z-2;
  const last=Math.min(150,Math.floor((end-3)/(step+1)));
  const output=[];
  for (let a=first; a<=last; a++) {
    const q=tables.previousPrime[Math.floor((end-3)/(a+1))];
    const low=end-q-2;
    if (low>z || a*q>=low) continue;
    const caps=new Uint32Array(a);
    for (let L=z; L>=low; L--) {
      const divisor=greatestAtMost(tables.divisors(L),a);
      const cap=Math.min(a*q*q-L,Math.floor((a*L-1)/divisor)-L);
      if (cap>caps[L%a]) caps[L%a]=cap;
    }
    output.push({a,caps});
  }
  return output;
}

function creditedTargets(roster) {
  const known=new Set(roster);
  for (let k=4; k*(k-1)/2-8<=6586; k++) {
    const triangle=k*(k-1)/2;
    const start=k>=33?-8:k>=5?-2:0;
    for (let offset=start; offset<=3; offset++) known.add(triangle+offset);
  }
  return known;
}

function unresolvedPairs(tables,roster) {
  const known=creditedTargets(roster),pairs=[];
  const totals={targetIntervals:0,coveredGaps:0,residualGaps:0,
    residualPairs:0,creditedPairs:0};
  for (let end=6586; end>=1565;) {
    const step=Math.min(end-1565,Math.max(1,Math.floor(end/200)));
    const lower=end-step, z=lower-2, rows=gapTables(end,z,tables);
    for (let g=3*Math.ceil((19*lower+1)/3); g<=24*end; g+=3) {
      const hit=rows.some(({a,caps})=>caps[(a-g%a)%a]>=g);
      if (hit) {totals.coveredGaps++;continue;}
      totals.residualGaps++;
      const low=Math.max(lower,Math.ceil(g/24)), high=Math.min(end,Math.floor((g-1)/19));
      for (let m=low; m<=high; m++) {
        totals.residualPairs++;
        if (known.has(m)) totals.creditedPairs++;
        else pairs.push([m,m+g]);
      }
    }
    totals.targetIntervals++;
    end=lower-1;
  }
  return {pairs,totals};
}

function ceilingLogRatio(n,d) {
  let power=0;
  while (d<n) {d*=2;power++;}
  return power;
}

function binomial(n,k) {
  let result=1n;
  for (let j=1; j<=Math.min(k,n-k); j++) {
    result=result*BigInt(n-j+1)/BigInt(j);
  }
  return result;
}

// An integer dyadic estimate decides which random constructions to try.
// Each chosen construction subsequently replays its exact union bound.
function candidate(m,c,baseline,tables) {
  const shifted=m-baseline+1;
  for (let r=1; r<=Math.ceil(shifted/19)+1; r++) {
    const L=m-baseline-r, product=c-baseline-r;
    for (const a of tables.divisors(product)) {
      const b=product/a;
      if (a<2 || b<2 || a>=L || b>=L) continue;
      if (greatestAtMost(tables.divisors(L),a)*b>=L) continue;
      const ell=Math.ceil(L/a);
      if (ell>b) continue;
      if (r===1) return {a,b,r,q:0};
      const q=tables.previousPrime[ell-1];
      if (q>=2 && r<=q+1 && q<b && b<=q*q) return {a,b,r,q};
      const edges=ell*(ell-1)/2;
      const bound=ell*ceilingLogRatio(3*b,ell)+ceilingLogRatio(r,1);
      if (bound<Math.floor(edges/r)) return {a,b,r,q:-1};
    }
  }
  return null;
}

function checkCandidate(m,c,baseline,w,tables) {
  const {a,b,r,q}=w, L=m-baseline-r, ell=Math.ceil(L/a);
  insist(a*b+r+baseline===c && a>=2 && b>=2 && ell>=2 && ell<=b,"total or size");
  insist(a<L && b<L,"at least two anchors of each type");
  for (let x=1; x<=a; x++) {
    insist(L%x!==0 || L/x>b,"forbidden divisor");
  }
  if (q===0) {insist(r===1,"single internal color");return "one";}
  if (q>0) {
    insist(tables.previousPrime[q]===q && r<=q+1 && a*q<L && q<b && b<=q*q,
      "plane or field");
    return "plane";
  }
  const pairs=BigInt(ell*(ell-1)/2), colors=BigInt(r);
  insist(r>=2 && binomial(b,ell)*colors*(colors-1n)**pairs<colors**pairs,"union bound");
  return "random";
}


function insideA(mode,x) {
  if (mode===0) return 0;
  if (mode===1) return Number(x>=2);
  return Math.max(0,x-1);
}

function toTail(mode,x) {
  return mode===2 ? x : mode===1 ? Number(x>0) : 0;
}

// These roles give h + xy + beta*x + alpha*y whenever x>=2 and y>=1.
// Factoring this expression makes it possible to search exact full totals.
function mixedCandidate(m,c,tables,logs) {
  for (const ai of [0,1,3]) for (let at=0; at<=2; at++) for (let bt=0; bt<=2; bt++) {
    if (ai!==3 && at!==2 && bt!==2) continue;
    const alpha=Number(bt===2), beta=Number(ai===3)+Number(at===2);
    const h=1+(ai===1?1:ai===3?-1:0)+Number(at===1)+Number(bt===1);
    for (let r=1; r<=Math.ceil(m/15)+4; r++) {
      const L=m-h-r+alpha*beta, product=c-h-r+alpha*beta;
      if (L<2 || product<=0) continue;
      for (const A of tables.divisors(product)) {
        const B=product/A, a=A-alpha, b=B-beta;
        if (a<2 || b<2 || A>m || B>2*m) continue;
        const base=1+insideA(ai,a)+toTail(at,a)+Number(bt===1);
        const ell=Math.ceil((m-r-base)/(a+alpha));
        if (ell<2 || ell>b) continue;
        let q=0;
        if (r>1) {
          q=tables.previousPrime[ell-1];
          if (q<2 || q+1<r || q>=b || b>q*q) {
            const logBound=logs[b]-logs[ell]-logs[b-ell]+Math.log(r)+
              (ell*(ell-1)/2)*Math.log1p(-1/r);
            if (logBound>=-1e-7) continue;
            q=-1;
          }
        }
        const lower=Math.max(2+alpha,Math.ceil(L/B));
        const upper=Math.min(A,Math.floor(L/(ell+beta)));
        if (lower<=upper && greatestAtMost(tables.divisors(L),upper)>=lower) continue;
        let possible=false;
        for (let x=0; x<=1; x++) {
          const needed=m-r-1-insideA(ai,x)-toTail(at,x)-Number(bt===1);
          const slope=x+alpha;
          if (slope===0 ? needed===0 : needed%slope===0 && needed/slope>=ell && needed/slope<=b) {
            possible=true;
          }
        }
        if (!possible) return {a,b,r,q,ai,at,bt,ell};
      }
    }
  }
  return null;
}

function checkMixed(m,c,w,tables) {
  const {a,b,r,q,ai,at,bt,ell}=w;
  const ordinary=(x,y)=>1+insideA(ai,x)+toTail(at,x)+toTail(bt,y)+x*y;
  insist(a>=2 && b>=ell && ell>=2 && r>=1,"mixed parameters");
  insist(ordinary(a,b)+r===c && ordinary(a,ell-1)+r<m,"mixed full count or small subset");
  if (q===0) insist(r===1,"mixed single-color mode");
  else if (q>0) insist(tables.previousPrime[q]===q && q<ell && q<b && b<=q*q && r<=q+1,
    "mixed affine-plane mode");
  else {
    const edges=BigInt(ell*(ell-1)/2), colors=BigInt(r);
    insist(r>=2 && binomial(b,ell)*colors*(colors-1n)**edges<colors**edges,
      "mixed exact union bound");
  }
  // Directly rule out every x after the B palette has become saturated.
  for (let x=0; x<=a; x++) {
    const start=ordinary(x,ell)+r, slope=x+Number(bt===2), delta=m-start;
    if (slope===0) insist(delta!==0,"mixed constant target");
    else insist(delta<0 || delta%slope!==0 || ell+delta/slope>b,"mixed attained target");
  }
  return q===0?"one":q>0?"plane":"random";
}

export function verifyTwentyFive(graphs,roster) {
  const tables=factorTables(25*6586+1), {pairs,totals}=unresolvedPairs(tables,roster);
  let pending=pairs;
  const baselines=[];
  for (let h=1; h<=4; h++) {
    const next=[],counts={h,one:0,plane:0,random:0};
    for (const [m,c] of pending) {
      const w=candidate(m,c,h,tables);
      if (w) counts[checkCandidate(m,c,h,w,tables)]++;
      else next.push([m,c]);
    }
    baselines.push(counts);
    pending=next;
  }
  const logs=[0];
  for (let n=1; n<=25*6586+1; n++) logs[n]=logs[n-1]+Math.log(n);
  const mixed={one:0,plane:0,random:0}, remaining=new Set();
  for (const [m,c] of pending) {
    const w=mixedCandidate(m,c,tables,logs);
    if (w) mixed[checkMixed(m,c,w,tables)]++;
    else remaining.add(m+":"+c);
  }
  const modes={}, statistics={ordinaryGraphs:0,orderedGraphs:0,finiteEdges:0,prefixPalettes:0,maxOrder:0};
  for (const row of graphs.ordinary) {
    const [m,c,a,b,d,code]=row;
    insist(row.length===6 && row.every(Number.isSafeInteger),"graph integers");
    insist(remaining.delete(m+":"+c),"unexpected or duplicate finite pair");
    const actual=verifyGraph([m],c,a,b,d,code);
    statistics.ordinaryGraphs++;
    statistics.finiteEdges+=actual.edges;
    statistics.prefixPalettes+=actual.patterns;
    statistics.maxOrder=Math.max(statistics.maxOrder,actual.order);
    modes[d]=(modes[d]??0)+1;
  }
  for (const row of graphs.ordered) {
    insist(remaining.delete(row.m+":"+row.c),"unexpected or duplicate ordered pair");
    const actual=verifyOrderedTemplate(row);
    statistics.orderedGraphs++;
    statistics.finiteEdges+=actual.finiteEdges;
    statistics.prefixPalettes+=actual.prefixPalettes;
    statistics.maxOrder=Math.max(statistics.maxOrder,actual.anchors);
  }
  insist(remaining.size===0,"uncovered finite pairs: "+remaining.size);
  const graphsSHA256=createHash("sha256").update(JSON.stringify(graphs)+"\n").digest("hex");
  return {targets:[1565,6586],...totals,baselines,mixed,...statistics,graphsByMarkerSize:modes,graphsSHA256};
}

if (typeof process!=="undefined" && process.argv[1] &&
    import.meta.url===new URL(process.argv[1],"file://").href) {
  const graphs=readJSON("./graphs-25.json"), roster=readJSON("../../affine-grid/all-c-targets-2598.json");
  console.log(JSON.stringify(verifyTwentyFive(graphs,roster),null,2));
}
export { factorTables, candidate, checkCandidate, mixedCandidate, checkMixed };
