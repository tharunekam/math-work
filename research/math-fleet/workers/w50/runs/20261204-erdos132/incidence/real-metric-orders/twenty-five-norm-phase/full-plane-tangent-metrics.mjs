import {build,search} from "./seventeen-digit-lifts.mjs";
import {cohort} from "./nineteen-digit-ten-lifts.mjs";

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

function zeroMetric(points,table,pinned) {
  const n = points.length;
  const digit = points.map(p => [p%5,Math.floor(p/25)%5]);
  const rows = [];
  function rectangle(a,d,b,c) {
    if (!pinned.has(table[points[a]][points[b]]) || !pinned.has(table[points[a]][points[c]])) return;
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
  if (rank !== n-3) return "affineRank"+rank;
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
    if(!pinned.has(code))continue;
    const a=plane[i][0]-plane[j][0], b=plane[i][1]-plane[j][1];
    const form=[a*a,2*a*b,b*b].map(mod);
    if (!first.has(code)) first.set(code,form);
    else metricRows.push(form.map((v,k)=>mod(v-first.get(code)[k])));
  }
  const metricRank=echelon(metricRows,3).rank;
  if(metricRank!==3)return "metricRank"+metricRank;
  return "zeroGram";
}

const V=Array.from({length:25},(_,i)=>i),mod5=x=>(x%5+5)%5,pack=(x,y)=>mod5(x)+5*mod5(y);
const sub=(a,b)=>pack(a%5-b%5,(a/5|0)-(b/5|0));
const mul=(a,b)=>pack(a%5*(b%5)-2*(a/5|0)*(b/5|0),a%5*(b/5|0)+(a/5|0)*(b%5));
const conj=z=>pack(z%5,-(z/5|0)),inv=a=>V.find(b=>mul(a,b)===1);
const difference=V.map(a=>V.map(b=>sub(a,b))),product=V.map(a=>V.map(b=>mul(a,b)));
const digit=z=>z%5+5*((z/25|0)%5),lane=z=>(z%25/5|0)+5*(z/125|0);
const transformations=[];
for(const s of V)for(const t of V)if(s!==t){
 const b=inv(sub(t,s));
 transformations.push({s,t,b,newDigit:V.map(d=>mul(sub(d,s),b))});
}
function orbit(F,seen){
 for(const {s,t,b,newDigit} of transformations){
  const dw=difference[F[t]][F[s]],G=new Uint8Array(25),K=new Uint8Array(25);
  for(const d of V){
   const k=newDigit[d],w=product[b][difference[difference[F[d]][F[s]]][product[k][dw]]];
   G[k]=w;K[conj(k)]=conj(w);
  }
  for(const a of [1,2,3,4])for(const data of [G,K])seen.add(String.fromCharCode(...data.map(w=>product[a][w])));
 }
}
const budget=[0,3,3,3,3],size=25,mode="tangent",table=build(mode),plans=cohort(budget,size,mode);
const seen=new Set(),stats={nodes:0},out={visits:0,classes:[],portfolios:plans.broad.palettes,feasible:plans.feasible.length};
for(const {palette} of plans.feasible)search(table,mode,palette,"nonaffine",stats,size,null,null,P=>{
 out.visits++;
 const F=new Uint8Array(25);for(const p of P)F[digit(p)]=lane(p);
 if(seen.has(String.fromCharCode(...F)))return;orbit(F,seen);
 const banks=Array.from({length:4},()=>new Set());
 for(let i=0;i<size;i++)for(let j=0;j<i;j++){const c=table[P[i]][P[j]];banks[c%5-1].add(c);}
 const choices=banks.map(S=>{const L=[...S].sort((a,b)=>a-b);if(L.length===3)return [L];if(L.length===2)return L.map(c=>[c]);return [[]];});
 const result={motion:[...F],banks:banks.map(S=>[...S].sort((a,b)=>a-b)),outcomes:{}};
 for(const a of choices[0])for(const b of choices[1])for(const c of choices[2])for(const d of choices[3]){
  const pinned=new Set([...a,...b,...c,...d]),answer=zeroMetric(P,table,pinned);
  result.outcomes[answer]=(result.outcomes[answer]||0)+1;
 }
 out.classes.push(result);
});
out.orbitImages=seen.size;out.cliqueNodes=stats.nodes;
console.log(JSON.stringify(out,null,2));
