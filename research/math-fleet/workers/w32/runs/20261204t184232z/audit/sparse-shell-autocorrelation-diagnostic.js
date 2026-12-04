"use strict";
// Exact integer autocorrelation diagnostic. Run with Node.js; no dependencies.
function runSparseShellDiagnostics() {
  function binom(n,k) { if(k<0||k>n)return 0; k=Math.min(k,n-k); let x=1; for(let j=1;j<=k;j++)x=x*(n-k+j)/j;return Math.round(x); }
  function allMultisets(L,m,fn) { const a=[]; function rec(lo,left){if(left===0){fn(a);return;}for(let x=lo;x<L;x++){a.push(x);rec(x,left-1);a.pop();}}rec(0,m); }
  function signature(a,L) { const out=Array(L).fill(0);out[0]=a.length;for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){let q=a[j]-a[i];out[q]+=q===0?2:1;}return out.join(","); }
  const cases=[[4,1],[8,1],[16,1],[4,2],[6,2],[8,2],[12,2],[16,2],[24,2],[32,2],[4,3],[6,3],[8,3],[12,3],[16,3],[4,4],[6,4],[8,4],[12,4]];
  const rows=[];
  for(const [L,k] of cases) {
    const seen=new Set();let enumerated=0;
    allMultisets(L,2*k,a=>{seen.add(signature(a,L));enumerated++;});
    if(enumerated!==binom(L+2*k-1,2*k))throw Error("enumeration mismatch");
    const pin=new Map();const zeros=Array(k).fill(0);let points=0;
    allMultisets(L,k,a=>{const key=signature(zeros.concat(a),L);pin.set(key,(pin.get(key)||0)+1);points++;});
    if(points!==binom(L+k-1,k))throw Error("point count mismatch");
    const maxPinFiber=Math.max(...pin.values());
    if(maxPinFiber>2*k*2**(2*k-2))throw Error("turnpike bound violation");
    rows.push({L,k,points,completeSumMultisets:enumerated,completeCrossPalette:seen.size,paletteOverPoints:seen.size/points,pinnedPalette:pin.size,maxPinnedFiber:maxPinFiber,rigorousPinnedFiberBound:2*k*2**(2*k-2)});
  }
  return {status:"Exact finite diagnostic; not Lean and not an asymptotic proof",model:"epsilon is a principal Nth root of(3+4i)/5 with N>=L; A consists of all k-fold sums of powers0..L-1, B=-A. Trace degreeN makes the integer autocorrelation signature exact.",rows};
}
console.log(JSON.stringify(runSparseShellDiagnostics(),null,2));
