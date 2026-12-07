"use strict";
// Run with node verify_rank_histogram_decoding.js. No packages are needed.
function requireFact(value, description) {
  if (!value) throw new Error(description);
}

function momentRow(p) {
  const b = 4 * (p - 1) + 1;
  return Array.from({length: p}, (_, t) => t * b * b + ((t * t) % p) * b + ((t * t * t) % p));
}

function verifyB3(row) {
  const sums = new Set();
  for (let i = 0; i < row.length; i++)
    for (let j = i; j < row.length; j++)
      for (let k = j; k < row.length; k++) {
        const s = row[i] + row[j] + row[k];
        requireFact(!sums.has(s), "triple collision");
        sums.add(s);
      }
  return sums.size;
}

function hist(a, m) {
  return a.map(i => Math.floor(i / m)).sort((i,j) => i-j).join(",");
}

function jointAudit(row) {
  const bySum = new Map(), roles = Array.from({length: 4}, () => []);
  row.forEach((v, i) => roles[i % 4].push(i));
  const widths = [1,2,4,8,16,32,64];
  let words = 0, pairs = 0;
  const same = widths.map(() => 0), determined = new Set();
  const five = [];
  for (let mask = 0; mask < 256; mask++) {
    const slots = Array.from({length: 8}, (_,i) => i).filter(i => (mask >>> i) & 1);
    if (slots.length === 5) five.push(slots);
  }
  for (const i of roles[0]) for (const j of roles[1])
    for (const k of roles[2]) for (const l of roles[3]) {
      const word = [i,j,k,l];
      const sum = word.reduce((a,n) => a + row[n], 0);
      words++;
      const prev = bySum.get(sum) || [];
      for (const u of prev) {
        const rec = u.concat(word);
        requireFact(new Set(rec).size === 8, "overlap in a genuine equal sum");
        for (let j = 0; j < five.length; j++) {
          const key = j + ":" + five[j].map(i => rec[i]).join(".");
          requireFact(!determined.has(key), "five prescribed slots have two completions");
          determined.add(key);
        }
        widths.forEach((m,i) => { if (hist(u,m) === hist(word,m)) same[i]++; });
        pairs++;
      }
      prev.push(word);
      bySum.set(sum,prev);
    }
  return {words, sums:bySum.size, unorderedNonidenticalComparisons:pairs,
    checkedFiveSlotKeys:determined.size, rankBinWidths:widths, matchingComparisons:same};
}

function gapAudit(row, b) {
  const types = [[],[]];
  for (let start=0; start+4*b <= row.length; start+=4*b) {
    for (let i=0;i<b;i++) for (let j=0;j<b;j++)
      for (let t=0;t<2;t++) {
        const lo=start+t*b+i,hi=start+(t+2)*b+j;
        types[t].push({lo,hi,d:row[hi]-row[lo]});
      }
  }
  const fibers = new Map();
  for(const a of types[0]) for(const b of types[1]) {
    const s=a.d+b.d, ids=[a.lo,a.hi,b.lo,b.hi];
    const bin=fibers.get(s)||[];
    for(const old of bin) {
      requireFact(old.every(i => !ids.includes(i)), "shared vertex in signed sum fiber");
      const u=[ids[1],ids[3],old[0],old[2]],v=[old[1],old[3],ids[0],ids[2]];
      requireFact(u.reduce((a,i)=>a+row[i],0)===v.reduce((a,i)=>a+row[i],0),"failed four-sum");
    }
    bin.push(ids);fibers.set(s,bin);
  }
  const occupancy={};
  for(const f of fibers.values()) occupancy[f.length]=(occupancy[f.length]||0)+1;
  return {rankBinWidth:4*b,edgesPerType:types[0].length,
    signedRecords:types[0].length*types[1].length,occupiedPhysicalSums:fibers.size,occupancy};
}

function orthogonalArray(p,h) {
  const t=h+2, n=2*h+2, xs=[];
  for(let i=1;i<=h+1;i++) xs.push(i,(p-i)%p);
  let checkedMinors=0, matchingRank;
  function rank(matrix) {
    const a=matrix.map(r=>r.slice()); let r=0;
    for(let c=0;c<a[0].length&&r<a.length;c++){
      let j=r;while(j<a.length&&a[j][c]===0) j++;
      if(j===a.length)continue;
      [a[r],a[j]]=[a[j],a[r]];
      let inv=1;while((inv*a[r][c])%p!==1)inv++;
      a[r]=a[r].map(v=>(v*inv)%p);
      for(let j=0;j<a.length;j++)if(j!==r){
        const k=a[j][c];
        for(let l=0;l<a[j].length;l++)a[j][l]=(a[j][l]-k*a[r][l]+p*p)%p;
      } r++;
    }return r;
  }
  const v=xs.map(x=>{const u=[1];while(u.length<t)u.push(u[u.length-1]*x%p);return u;});
  function visit(i,chosen){
    if(chosen.length===t){requireFact(rank(chosen)===t,"singular evaluation minor");checkedMinors++;return;}
    for(let j=i;j<=n-t+chosen.length;j++) visit(j+1,chosen.concat([v[j]]));
  }
  visit(0,[]);
  const d=[];for(let j=0;j<h+1;j++)d.push(v[2*j].map((x,i)=>(x+p-v[2*j+1][i])%p));
  matchingRank=rank(d);
  requireFact(matchingRank===Math.floor(t/2),"wrong symmetric matching rank");
  return {p,h,determiningSlots:t,checkedMinors,matchingRank};
}
function conicAudit(p){
  const fibers=new Map(), tally=new Map(), residues=new Set();
  for(let i=1;i<p;i++)residues.add(i*i%p);
  const key=v=>v.reduce((a,t)=>a*p+t,0);
  for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let c=0;c<p;c++)for(let d=0;d<p;d++){
    const t=[a,b,c,d];
    const s=key([1,2,3].map(k=>t.reduce((sum,i)=>sum+i**k,0)%p));
    const old=fibers.get(s)||[];old.push(t);fibers.set(s,old);
  }
  for(const rows of fibers.values())for(const a of rows)for(const b of rows){
    const ds=a.map((v,i)=>(v+p-b[i])%p);if(ds.includes(0))continue;
    const k=key(ds);tally.set(k,(tally.get(k)||0)+1);
  }
  let tested=0,max=0;
  for(let a=1;a<p;a++)for(let b=1;b<p;b++)for(let c=1;c<p;c++){
    const d=(3*p-a-b-c)%p;if(!d)continue;const ds=[a,b,c,d];
    const chi=residues.has(a*b*c*d%p)?1:-1;
    const rhsZero=ds.reduce((v,i)=>v+i**3,0)%p===0;
    const expected=rhsZero?p*(p+(p-1)*chi):p*(p-chi);
    requireFact(expected===tally.get(key(ds)),"wrong conic fiber");
    tested++;max=Math.max(max,expected);
  }
  return {p,allNonzeroZeroSumOffsets:tested,largestFiber:max};
}
function audit(){
  const row=momentRow(61), long=momentRow(151);
  return {momentChart61VerifiedUnorderedTriples:verifyB3(row),joint:jointAudit(row),
    momentChart151VerifiedUnorderedTriples:verifyB3(long),
    shortRankGaps:[2,4,8,16].map(b=>gapAudit(long,b)),
    fullConicFibers:[5,7,11,13].map(conicAudit),
    limitedIndependenceBenchmarks:[2,3,4,5].map(h=>orthogonalArray(17,h))};
}
if (typeof process !== "undefined") console.log(JSON.stringify(audit(),null,2));
