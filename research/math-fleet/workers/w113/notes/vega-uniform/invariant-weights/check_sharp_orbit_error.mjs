import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

// Each entry of the integer matrix represents 80 times the polarized averaged energy.
function buildTransferMatrix(guard) {
  const match = guard.match(/def rowMask[\s\S]*?\| _ => 0/);
  if (!match) throw Error("Missing original Vega13 adjacency guard");
  const rows = [...match[0].matchAll(/\| (\d+) => (\d+)/g)].map((m, i) => {
    if (Number(m[1]) !== i) throw Error("Noncanonical vertex numbering");
    return Number(m[2]);
  });
  const vertices = rows.map((_, i) => i);
  const adjacent = (i, j) => (rows[i] >> j) & 1;
  const edges = vertices.flatMap(i => vertices.filter(j => j > i && adjacent(i,j)).map(j => [i,j]));
  if (rows.length !== 13 || edges.length !== 28 || vertices.some(i => adjacent(i,i) || vertices.some(j => adjacent(i,j) !== adjacent(j,i)))) throw Error("Wrong original graph");

  const degrees = vertices.map(i => vertices.reduce((n,j) => n + adjacent(i,j), 0));
  const permutations = [];
  function extend(prefix, used) {
    const index = prefix.length;
    if (index === vertices.length) {
      permutations.push(prefix);
      return;
    }
    for (const j of vertices) {
      if ((used >> j) & 1 || degrees[index] !== degrees[j]) continue;
      if (prefix.some((v,k) => adjacent(index,k) !== adjacent(j,v))) continue;
      extend([...prefix,j], used | (1 << j));
    }
  }
  extend([],0);
  if (permutations.length !== 8) throw Error("Wrong automorphism order");
  const directions = vertices.flatMap(i => vertices
    .filter(j => j !== i && permutations.some(p => p[i] === j))
    .map(j => [i, j]));
  function selectLinear(permutation, direction, full, pivot) {
    const [increase, decrease] = direction;
    const v = vertices.map(i => {
      if (!((full >> i) & 1)) return 0;
      return Number(permutation[i] === increase) - Number(permutation[i] === decrease);
    });
    v[pivot] = -v.reduce((a,b) => a+b, 0);
    return v;
  }
  const originalPolicies = [[368,9],[428,10]];
  const maps = directions.map(direction => permutations.map(p =>
    originalPolicies.map(([full,pivot]) => selectLinear(p,direction,full,pivot))));
  const polar = (x,y) => edges.reduce((t,[i,j]) => t+x[i]*y[j]+x[j]*y[i], 0);
  const matrix = maps.map(x => maps.map(y => x.reduce((v,xg,i) =>
    v + polar(xg[0],y[i][0]) + 4*polar(xg[1],y[i][1]), 0)));
  if (matrix.some((r,i) => r.some((x,j) => !Number.isInteger(x) || x !== matrix[j][i]))) throw Error("Invalid polarization");
  return {directions, matrix, permutations, edges};
}

// Every non-D transfer belongs to one of the two other four-vertex orbits.
// Their mutual bilinear form vanishes. Holding D fixed reduces their support to one move.
function checkClosedForm(graph) {
  const { directions, matrix } = graph;
  const inD = new Set([5,6,8,9]);
  const dRows = [], otherRows = [];
  directions.forEach(([i], k) => (inD.has(i) ? dRows : otherRows).push(k));
  const index = (i,j) => directions.findIndex(([a,b]) => a===i && b===j);
  function coordinates([i,j]) {
    const v = Array(13).fill(0);
    v[i] = 1; v[j] = -1;
    return [v[5]+v[6], v[5]-v[6], v[8]-v[9]];
  }
  for (const i of dRows) {
    const [x,y,z] = coordinates(directions[i]);
    for (const j of dRows) {
      const [X,Y,Z] = coordinates(directions[j]);
      if (matrix[i][j] !== 8*x*X - 12*(y*Y+z*Z)) throw Error("Incorrect D quadratic form");
    }
  }
  const transferCoefficients = otherRows.map(i => {
    if (otherRows.some(j => matrix[i][j] !== 0)) throw Error("Nonzero outside-D interaction");
    const xCoefficient = matrix[i][index(5,8)] + matrix[i][index(6,9)];
    const yCoefficient = matrix[i][index(5,6)];
    const zCoefficient = matrix[i][index(8,9)];
    if (xCoefficient !== 0 || Math.abs(yCoefficient) > 24 || Math.abs(zCoefficient) > 24) {
      throw Error("Incorrect linear interaction bound");
    }
    return {move:directions[i], numerator:[xCoefficient,yCoefficient,zCoefficient]};
  });
  return {pureDCoefficients:[8,-12,-12], commonDenominator:80,
          withinDChecks:dRows.length*dRows.length,
          outsideDChecks:otherRows.length*otherRows.length, transferCoefficients};
}

function sharpCoefficient(directions, matrix) {
 const D = new Set([5, 6, 8, 9]);
 const nonD = directions.map((d, i) => D.has(d[0]) ? -1 : i).filter(i => i >= 0);
 const inD = directions.map((d, i) => D.has(d[0]) ? i : -1).filter(i => i >= 0);
 if (nonD.length !== 24 || inD.length !== 12 || nonD.some(i => nonD.some(j => matrix[i][j] !== 0))) throw Error("non-D transfers are not mutually isotropic");
 const supports = new Map();
 const dVertices = [...D];
 for(let sign = 1; sign < 15; sign++) {
   const plus = new Set(dVertices.filter((v,i) => (sign >> i) & 1));
   const moves = inD.filter(i => plus.has(directions[i][0]) && !plus.has(directions[i][1]));
   for(const extra of [-1,...nonD]) {
     const vertices = extra < 0 ? moves : [extra,...moves];
     for(let mask = 1; mask < (1 << vertices.length); mask++) {
       const s = vertices.filter((_,i) => (mask >> i) & 1).sort((a,b) => a-b);
       supports.set(s.join(","),s);
     }
   }
 }
 const gcd=(a,b) => b ? gcd(b, a % b) : a < 0n ? -a : a;
 const f=(n,d) => {if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g]};
 function det(input) {
   const v = input.map(x => [...x]), n = v.length; let pivot = 1n, parity = 1n;
   for(let k=0;k<n-1;k++){
     let i=k; while(i<n && v[i][k]===0n)i++;
     if(i===n)return 0n;
     if(i!==k){[v[i],v[k]]=[v[k],v[i]];parity=-parity}
     const current=v[k][k];
     for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){
       const t=v[i][j]*current-v[i][k]*v[k][j];
       if(t%pivot!==0n)throw Error("inexact Bareiss step");
       v[i][j]=t/pivot;
     }
     pivot=current;
   }
   return parity*v[n-1][n-1];
 }
 let best=[0n,1n],attainers=[],interiorCandidates=0,singular=0,nonpositive=0;
 for(const s of supports.values()){
   const k=s.length, augmented=s.map(i=>[...s.map(j=>BigInt(matrix[i][j])),-1n]);
   augmented.push([...s.map(()=>1n),0n]);
   const denominator=det(augmented);if(!denominator){singular++;continue}
   const solve=col=>det(augmented.map((r,i)=>r.map((x,j)=>j===col?(i===k?1n:0n):x)));
   const weights=s.map((_,i)=>f(solve(i),denominator));
   if(weights.some(([n])=>n<=0n)){nonpositive++;continue}
   interiorCandidates++;
   const value=f(solve(k),denominator*80n);
   const diff=value[0]*best[1]-best[0]*value[1];if(diff>0n){best=value;attainers=[]}
   if(diff>=0n)attainers.push({moves:s.map(i=>directions[i]),weights:weights.map(p=>p.join("/"))});
 }
 return {supports:supports.size,singular,nonpositive,interiorCandidates,sharpConstant:best.join("/"),attainerCount:attainers.length,example:attainers[0],all:attainers};
}

// Independently evaluate all original selectors on a rational interior example.
function originalAttainer(graph) {
  const denominator = 8000;
  const center = [80,720,720,80,800,1000,1000,720,1000,1000,720,80,80];
  const weights = center.slice();
  for (const [index, amount] of [[1,5],[2,-5],[5,3],[9,-3]]) weights[index] += amount;
  const total = x => x.reduce((a,b) => a+b, 0);
  const variation = total(weights.map((a,i) => Math.abs(a-center[i]))) / 2;
  if (total(weights) !== denominator || variation !== 8) throw Error("Invalid sharp direction");
  function averageNumerator(w) {
    let answer = 0;
    for (const p of graph.permutations) {
      for (const [mask, pivot, coefficient] of [[368,9,1],[428,10,4]]) {
        const x = p.map((j,i) => ((mask >> i) & 1) ? w[j] : 0);
        x[pivot] = denominator/2-total(x);
        if (x[pivot]<0 || x[pivot]>w[p[pivot]] || total(x)!==denominator/2) throw Error("Infeasible original half");
        answer += coefficient*graph.edges.reduce((s,[i,j]) => s+x[i]*x[j], 0);
      }
    }
    return answer;
  }
  const centerValue=averageNumerator(center), finalValue=averageNumerator(weights);
  const excess=finalValue-centerValue;
  if (160*centerValue!==3*40*denominator**2 || 80*excess!==9*40*variation**2) throw Error("Sharp excess was not attained on the original physical graph");
  return {denominator, center, weights, variationNumerator:variation, averageEnergyDenominator:40*denominator**2, centerNumerator:centerValue, perturbedNumerator:finalValue, excessNumerator:excess};
}

const load = (name) => readFileSync(new URL(name,import.meta.url), "utf8");
const guard = load("../../c00-sharpness/C00PrimitiveGuard.lean");
const stored = JSON.parse(load("sharp-orbit-error.json"));
if (createHash("sha256").update(guard).digest("hex") !== stored.graph_guard_sha256) throw Error("Wrong original graph guard");
const graph = buildTransferMatrix(guard);
const { all, ...optimization } = sharpCoefficient(graph.directions, graph.matrix);
const found = {
  edgeCount: graph.edges.length,
  automorphisms: graph.permutations.length,
  orientedUnitTransfers: graph.directions.length,
  optimization,
  closedForm: checkClosedForm(graph),
  allMaximizingEnumeratedFaces: all,
  independentPhysicalExample: originalAttainer(graph)
};
if (JSON.stringify(stored.computation) !== JSON.stringify(found)) throw Error("Different exact optimization");
console.log(JSON.stringify(found,null,2));
