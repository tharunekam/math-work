import {readFileSync} from "node:fs";
import {verifyGraph} from "../../bounded-nine-model.mjs";
import {verifyOrderedTemplate} from "../../ordered-endpoints/ordered-endpoints.mjs";
import {screenBand,relaxedWitness,checkRelaxed} from "./screen-bands.mjs";

function requireTrue(ok, message) {
  if (!ok) throw new Error(message);
}

function primeTable(n) {
  const composite=new Uint8Array(n+1);
  const prime=new Uint32Array(n+1);
  for (let p=2; p*p<=n; p++) {
    if (!composite[p]) for (let k=p*p; k<=n; k+=p) composite[k]=1;
  }
  for (let i=2; i<=n; i++) prime[i]=composite[i] ? prime[i-1] : i;
  return {prime};
}

function binomial(n,k) {
  let coefficient=1n;
  for (let i=1; i<=Math.min(k,n-k); i++) {
    coefficient=coefficient*BigInt(n-i+1)/BigInt(i);
  }
  return coefficient;
}

function checkProbability(b,ell,r) {
  const edges=BigInt(ell*(ell-1)/2);
  return binomial(b,ell)*BigInt(r)*BigInt(r-1)**edges < BigInt(r)**edges;
}

// Logarithms only discard candidates. Every positive decision is independently
// made using the integer inequality for the union bound.
function randomWitness(m,c,logFactorial) {
  for (let a=2; a<=Math.min(250,m-2); a++) {
    const high=Math.floor((c-2)/a);
    for (let b=high,r=c-1-a*high; r<m-1 && b>=2; b--,r+=a) {
      if (r<2) continue;
      const L=m-1-r, ell=Math.ceil(L/a);
      if (b>=L || ell>b || ell<2) continue;
      const edges=ell*(ell-1)/2;
      if (edges<r) break;
      const logBound=logFactorial[b]-logFactorial[ell]-logFactorial[b-ell]+
        Math.log(r)+edges*Math.log1p(-1/r);
      if (logBound>=-0.000001) continue;
      let hasDivisor=false;
      for (let d=Math.ceil(L/b); d<=a; d++) if (L%d===0) {hasDivisor=true;break;}
      if (!hasDivisor && checkProbability(b,ell,r)) return {a,b,r,ell};
    }
  }
  return null;
}

function replayRandom(m,c,witness) {
  const {a,b,r,ell}=witness, L=m-1-r;
  requireTrue(1+a*b+r===c && a>=2 && b>=ell && ell>=2 && r>=2,"random total");
  requireTrue((ell-1)*a<L && L<=ell*a,"B subset threshold");
  for (let d=1; d<=a; d++) {
    requireTrue(L%d!==0 || L/d>b,"random divisor");
  }
  requireTrue(checkProbability(b,ell,r),"exact probability");
}

export function checkTwenty() {
  const {holes,...statistics}=screenBand(15,20);
  const tables=primeTable(Math.max(...holes.map(row=>row[0])));
  const logFactorial=[0];
  const maxTotal=Math.max(...holes.map(row=>row[1]));
  for (let n=1; n<=maxTotal; n++) logFactorial.push(logFactorial[n-1]+Math.log(n));

  const needsGraph=new Set();
  let oneColor=0, affine=0, random=0;
  for (const [m,c] of holes) {
    const sharp=relaxedWitness(m,c,tables);
    if (sharp) {
      checkRelaxed(m,c,sharp);
      if (sharp.r===1) oneColor++; else affine++;
      continue;
    }
    const witness=randomWitness(m,c,logFactorial);
    if (witness) {
      replayRandom(m,c,witness);
      random++;
    } else needsGraph.add(m+":"+c);
  }

  const graphURL=new URL("./graphs-twenty.json",import.meta.url);
  const {homogeneous,ordered}=JSON.parse(readFileSync(graphURL,"utf8"));
  let edges=0,palettes=0,maxAnchors=0;
  for (const [m,c,a,b,d,code] of homogeneous) {
    requireTrue(needsGraph.delete(m+":"+c),"unexpected ordinary graph");
    const proof=verifyGraph([m],c,a,b,d,code);
    edges+=proof.edges;
    palettes+=proof.patterns;
    maxAnchors=Math.max(maxAnchors,proof.order);
  }
  for (const row of ordered) {
    requireTrue(needsGraph.delete(row.m+":"+row.c),"unexpected ordered graph");
    const proof=verifyOrderedTemplate(row);
    edges+=proof.finiteEdges;
    palettes+=proof.prefixPalettes;
    maxAnchors=Math.max(maxAnchors,proof.anchors);
  }
  requireTrue(needsGraph.size===0,"uncovered graph pair");
  return {...statistics,relaxedOneColor:oneColor,relaxedPlane:affine,exactRandom:random,
    homogeneousGraphs:homogeneous.length,orderedGraphs:ordered.length,finiteEdges:edges,
    prefixPalettes:palettes,maxAnchors,residual:0};
}

if (typeof process!=="undefined" && process.argv[1] &&
    import.meta.url===new URL(process.argv[1],"file://").href) {
  console.log(JSON.stringify(checkTwenty(),null,2));
}
