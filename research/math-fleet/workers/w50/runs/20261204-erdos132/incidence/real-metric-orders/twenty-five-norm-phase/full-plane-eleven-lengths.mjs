import {build,search} from "./seventeen-digit-lifts.mjs";
import {cohort} from "./nineteen-digit-ten-lifts.mjs";
import {affineDirectionMasks,certifyDirections} from "./twenty-one-digit-eleven-lifts.mjs";

const prime = 101;
const mod = x => (x%prime+prime)%prime;

function echelon(rows,n) {
  const pivots = new Array(n);
  let rank = 0;
  for (const row of rows) for (let i = 0; i < n; i++) {
    const v = row[i];
    if (!v) continue;
    if (pivots[i]) {
      for (let j = i; j < n; j++) row[j] = mod(row[j]-v*pivots[i][j]);
    } else {
      let inv = 1;
      while (inv*v%prime !== 1) inv++;
      for (let j = i; j < n; j++) row[j] = mod(row[j]*inv);
      pivots[i] = row;
      rank++;
      break;
    }
  }
  return {pivots,rank};
}

function zeroMetric(points,table) {
  const n = points.length;
  const digit = points.map(p => [p%5,Math.floor(p/25)%5]);
  const rows = [];
  function rectangle(a,d,b,c) {
    if (table[points[a]][points[b]] !== table[points[c]][points[d]] ||
        table[points[a]][points[c]] !== table[points[b]][points[d]]) return;
    const ux=digit[a][0]-digit[d][0], uy=digit[a][1]-digit[d][1];
    const vx=digit[b][0]-digit[c][0], vy=digit[b][1]-digit[c][1];
    if ((ux*vy-uy*vx)%5 === 0) return;
    const row = new Uint8Array(n);
    row[a]=row[d]=1;
    row[b]=row[c]=prime-1;
    rows.push(row);
  }
  for (let a=0; a<n; a++) for (let b=0; b<a; b++)
    for (let c=0; c<b; c++) for (let d=0; d<c; d++) {
      rectangle(a,b,c,d); rectangle(a,c,b,d); rectangle(a,d,b,c);
    }
  const {pivots,rank} = echelon(rows,n);
  if (rank >= n-2) return "collinear";
  if (rank !== n-3) throw Error("unresolved affine dimension");
  const free = Array.from({length:n},(_,i)=>i).filter(i=>!pivots[i]);
  // Every row has sum zero. The third nullspace basis vector equals one
  // minus the other two, so physical differences have two free coordinates.
  const plane = Array.from({length:n},()=>[0,0]);
  for (let d=0; d<2; d++) plane[free[d]][d]=1;
  for (let i=n-1; i>=0; i--) if (pivots[i]) for (let d=0; d<2; d++) {
    let entry=0;
    for (let j=i+1; j<n; j++) entry-=pivots[i][j]*plane[j][d];
    plane[i][d]=mod(entry);
  }
  const first = new Map(), metricRows=[];
  for (let i=0; i<n; i++) for (let j=0; j<i; j++) {
    const code=table[points[i]][points[j]];
    const a=plane[i][0]-plane[j][0], b=plane[i][1]-plane[j][1];
    const form=[a*a,2*a*b,b*b].map(mod);
    if (!first.has(code)) first.set(code,form);
    else metricRows.push(form.map((v,k)=>mod(v-first.get(code)[k])));
  }
  if (echelon(metricRows,3).rank !== 3) throw Error("nonzero metric remains");
  return "zeroGram";
}

const witness = [[-4,2],[-3,-1],[-3,0],[-3,1],[-3,2],[-2,-1],[-2,0],[-2,1],[-2,2],[-2,3],
  [-1,-2],[-1,-1],[-1,0],[-1,1],[-1,2],[0,-3],[0,-2],[0,-1],[0,0],[0,1],
  [1,-2],[1,-1],[1,0],[1,1],[2,-2]];
const digits = new Set(witness.map(([x,y])=>((x%5+5)%5)+5*((y%5+5)%5)));
const frequencies = {};
for (let i=0; i<witness.length; i++) for (let j=0; j<i; j++) {
  const x=witness[i][0]-witness[j][0], y=witness[i][1]-witness[j][1];
  const norm=x*x+x*y+y*y;
  frequencies[norm]=(frequencies[norm]||0)+1;
}
if (digits.size !== 25 || Object.keys(frequencies).length !== 11) throw Error("invalid witness");

const result=[];
for (const B of [[0,2,2,3,3],[0,2,3,2,3],[0,2,3,3,2],[0,4,2,2,2]]) {
  const local=[];
  for (const mode of ["ring","tangent"]) {
    const {broad,feasible}=cohort(B,25,mode), table=build(mode), stats={nodes:0};
    const rejected={zeroGram:0,collinear:0};
    for (const {palette} of feasible) {
      search(table,mode,palette,mode==="ring"?"any":"nonaffine",stats,25,null,null,P=>{
        const banks=Array.from({length:4},()=>new Set());
        for (let i=0; i<25; i++) for (let j=0; j<i; j++) {
          const code=table[P[i]][P[j]];
          banks[code%5-1].add(code);
        }
        if (!banks.every((slots,h)=>slots.size===B[h+1])) throw Error("a non-pinned slot survived");
        rejected[zeroMetric(P,table)]++;
      });
    }
    local.push({mode,portfolios:broad.palettes,feasible:feasible.length,rejected});
  }
  const {slopes,masks}=affineDirectionMasks(B);
  let covered=0;
  for (const {D} of masks) {
    const c=certifyDirections(24,D);
    if (c.count!==1 || c.covered!==1 || c.fail) throw Error("unexcluded affine mask");
    covered++;
  }
  result.push({budget:B.slice(1),local,affineSlopes:slopes.length,affineMasks:covered});
}
console.log(JSON.stringify({modulus:prime,lower:result,distinctDigits:digits.size,frequencies},null,2));
