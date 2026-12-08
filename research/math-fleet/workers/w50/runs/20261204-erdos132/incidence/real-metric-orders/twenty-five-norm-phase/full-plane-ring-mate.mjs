import {build,search} from "./seventeen-digit-lifts.mjs";
import {cohort} from "./nineteen-digit-ten-lifts.mjs";

// Exact integer affine reconstruction and trilateration for a ring-chart profile.
const gcd=(x,y)=>{x=x<0n?-x:x;y=y<0n?-y:y;while(y){const r=x%y;x=y;y=r;}return x;};
function primitive(row){let d=0n;for(const x of row)d=gcd(d,x);if(!d)return row;
 if(row.find(x=>x)!==undefined&&row.find(x=>x)<0n)d=-d;return row.map(x=>x/d);}
function pivotRows(raw,n){
 const piv=Array(n),picked=[];
 for(const original of raw){let row=original.map(x=>(Number(x%101n)+101)%101);
  for(let j=0;j<n;j++)if(row[j]){
   if(!piv[j]){const z=row[j];let inv=1;while(inv*z%101!==1)inv++;piv[j]=row.map(x=>x*inv%101);picked.push(original);break;}
   const v=row[j];row=row.map((x,k)=>(x-v*piv[j][k]+101*101)%101);
  }
 }return picked;
}
function exactEchelon(rows,n){
 const piv=Array(n);
 for(const item of rows){let row=item;
  for(let i=0;i<n;i++)if(row[i]){
   if(!piv[i]){piv[i]=primitive(row);break;}
   const a=piv[i][i],b=row[i];row=primitive(row.map((x,k)=>a*x-b*piv[i][k]));
  }
 }return piv;
}
function kernelVector(piv,j){
 let N=Array(piv.length).fill(0n),D=1n;N[j]=1n;
 for(let i=piv.length-1;i>=0;i--)if(piv[i]){
  let S=0n;for(let k=i+1;k<N.length;k++)S-=piv[i][k]*N[k];
  const b=piv[i][i],g=gcd(S,b),scale=b/g;N=N.map(x=>x*scale);D*=scale;N[i]=S/g;
 }
 return {N,D};
}
function exactProfile(F,pin,table){
 const V=Array.from({length:25},(_,i)=>i),P=V.map(d=>d%5+5*(F[d]%5)+25*((d/5|0)+5*(F[d]/5|0)));
 const C=V.map(i=>V.map(j=>table[P[i]][P[j]])),pinned=new Set(pin),rows=[];
 function relation(a,d,b,c){
  if(!pinned.has(C[a][b])||!pinned.has(C[a][c])||C[a][b]!==C[c][d]||C[a][c]!==C[b][d])return;
  const D=((a%5-d%5)*((b/5|0)-(c/5|0))-((a/5|0)-(d/5|0))*(b%5-c%5))%5;if(!D)return;
  const row=Array(25).fill(0n);row[a]=row[d]=1n;row[b]=row[c]=-1n;rows.push(row);
 }
 for(let a=0;a<25;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++){
  relation(a,b,c,d);relation(a,c,b,d);relation(a,d,b,c);
 }
 const exact=exactEchelon(pivotRows(rows,25),25),free=V.filter(i=>!exact[i]);
 if(free.length!==3)throw Error("expected rank-22 profile");
 const U=kernelVector(exact,free[0]),W=kernelVector(exact,free[1]);
 const loc=V.map(i=>[U.N[i]*W.D,W.N[i]*U.D]);
 let gc=0n;for(const p of loc)for(const z of p)gc=gcd(gc,z);for(const p of loc)for(let k=0;k<2;k++)p[k]/=gc;
 for(const row of rows)for(let k=0;k<2;k++)if(row.reduce((s,x,i)=>s+x*loc[i][k],0n))return {outcome:"extra-affine-rank"};
 const ref=new Map(),metrics=[];
 for(let i=0;i<25;i++)for(let j=0;j<i;j++)if(pinned.has(C[i][j])){
  const x=loc[i][0]-loc[j][0],y=loc[i][1]-loc[j][1],v=[x*x,2n*x*y,y*y],k=C[i][j];
  if(!ref.has(k))ref.set(k,v);else metrics.push(v.map((b,m)=>b-ref.get(k)[m]));
 }
 const sel=pivotRows(metrics,3);if(sel.length!==2)throw Error("expected a one-parameter metric");
 const [a,b]=sel;let G=primitive([a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]);
 if(metrics.some(row=>row.reduce((s,x,i)=>s+x*G[i],0n)))return {outcome:"inconsistent-gram"};
 const [A,B,K]=G;if(A<=0n||A*K<=B*B)return {outcome:"non-positive-gram"};
 const norm=(x,y)=>A*x*x+2n*B*x*y+K*y*y;
 const lengths=Array.from({length:5},()=>new Set()),bankOf=new Map();
 let max=0n;
 for(let i=0;i<25;i++)for(let j=0;j<i;j++){
  const l=norm(loc[i][0]-loc[j][0],loc[i][1]-loc[j][1]),h=C[i][j]%5;
  if(l===0n || (bankOf.has(l)&&bankOf.get(l)!==h))return {outcome:"inconsistent-residue-norm"};
  bankOf.set(l,h);lengths[h].add(l);if(l>max)max=l;
 }
 if(lengths.some(L=>L.size>3))return {outcome:"representative-budget"};
 const satur=lengths.map(L=>L.size===3);let extras=0,diameters=0;const examples=[];
 for(const marked of V){
  const anchor=V.filter(i=>i!==marked&&satur[C[i][marked]%5]),p=anchor[0],q=anchor[1];
  const x0=loc[p][0],y0=loc[p][1];
  const vec=i=>[loc[i][0]-x0,loc[i][1]-y0];
  const [x1,y1]=vec(q),r=anchor.find(i=>{const [x,y]=vec(i);return x*y1!==y*x1;});
  if(r===undefined)throw Error("three noncollinear saturated anchors required");
  const [x2,y2]=vec(r),c11=2n*(A*x1+B*y1),c12=2n*(B*x1+K*y1),
   c21=2n*(A*x2+B*y2),c22=2n*(B*x2+K*y2),det=c11*c22-c12*c21;
  const targets=new Set();
  for(const l0 of lengths[C[p][marked]%5])for(const l1 of lengths[C[q][marked]%5])for(const l2 of lengths[C[r][marked]%5]){
   const b1=norm(x1,y1)-l1+l0,b2=norm(x2,y2)-l2+l0;
   const x=c22*b1-c12*b2,y=c11*b2-c21*b1;
   if(norm(x,y)!==l0*det*det)continue;
   const X=x+x0*det,Y=y+y0*det,key=X+","+Y;
   if(targets.has(key)||loc.some(([u,v])=>X===u*det&&Y===v*det))continue;targets.add(key);
   const colors=lengths.map(L=>new Set([...L].map(v=>v*det*det)));
   let otherMax=max*det*det;
   for(const i of V)if(i!==marked){
    const l=norm(X-det*loc[i][0],Y-det*loc[i][1]),h=C[i][marked]%5;
    colors[h].add(l);if(l>otherMax)otherMax=l;
   }
   if(colors.some(L=>L.size>3))continue;
   extras++;
   const inner=norm(X-det*loc[marked][0],Y-det*loc[marked][1]);
   if(inner>otherMax){diameters++;if(examples.length<5)examples.push({marked,X:String(X),Y:String(Y),den:String(det)});}
  }
 }
 return {outcome:"physical",representativeLengths:lengths.slice(1).map(L=>[...L].map(String)),extras,diameters,examples};
}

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
const mod25=x=>(x%25+25)%25;
const subR=(a,b)=>mod25(a%25-b%25)+25*mod25((a/25|0)-(b/25|0));
const mulR=(a,b)=>mod25(a%25*(b%25)-2*(a/25|0)*(b/25|0))+25*mod25(a%25*(b/25|0)+(a/25|0)*(b%25));
const conjR=a=>a%25+25*mod25(-(a/25|0));
const invR=a=>{const n=mod25((a%25)**2+2*(a/25|0)**2);let b=1;while(b*n%25!==1)b++;return mulR(b,conjR(a));};
function orbit(F,seen){
 const P=V.map(d=>d%5+5*(F[d]%5)+25*((d/5|0)+5*(F[d]/5|0)));
 for(const s of P)for(const t of P)if(s!==t){
  const b=invR(subR(t,s)),G=new Uint8Array(25),K=new Uint8Array(25);
  for(const p of P){const q=mulR(subR(p,s),b),r=conjR(q);G[digit(q)]=lane(q);K[digit(r)]=lane(r);}
  seen.add(String.fromCharCode(...G));seen.add(String.fromCharCode(...K));
 }
}
const budget=[0,3,3,3,3],size=25,mode="ring",table=build(mode),plans=cohort(budget,size,mode);
const seen=new Set(),stats={nodes:0},out={visits:0,classes:[],portfolios:plans.broad.palettes,feasible:plans.feasible.length};
for(const {palette} of plans.feasible)search(table,mode,palette,"any",stats,size,null,null,P=>{
 out.visits++;
 const F=new Uint8Array(25);for(const p of P)F[digit(p)]=lane(p);
 if(seen.has(String.fromCharCode(...F)))return;orbit(F,seen);
 const banks=Array.from({length:4},()=>new Set());
 for(let i=0;i<size;i++)for(let j=0;j<i;j++){const c=table[P[i]][P[j]];banks[c%5-1].add(c);}
 const choices=banks.map(S=>{const L=[...S].sort((a,b)=>a-b);if(L.length===3)return [L];if(L.length===2)return L.map(c=>[c]);return [[]];});
 const result={motion:[...F],uncertified:[],banks:banks.map(S=>[...S].sort((a,b)=>a-b)),outcomes:{}};
 for(const a of choices[0])for(const b of choices[1])for(const c of choices[2])for(const d of choices[3]){
  const pinned=new Set([...a,...b,...c,...d]),answer=zeroMetric(P,table,pinned);
  result.outcomes[answer]=(result.outcomes[answer]||0)+1;
  if(answer!=="collinear" && answer!=="zeroGram")result.uncertified.push({pinned:[...pinned],answer,...exactProfile(F,[...pinned],table)});
 }
 out.classes.push(result);
});
out.orbitImages=seen.size;out.cliqueNodes=stats.nodes;
console.log(JSON.stringify(out,null,2));
