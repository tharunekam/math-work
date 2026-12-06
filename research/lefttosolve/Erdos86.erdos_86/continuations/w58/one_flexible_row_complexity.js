'use strict';

// Run with node one_flexible_row_complexity.js. All counts in these finite tests are integers.
function verify(condition, message) {
  if (!condition) throw new Error(message);
}
function parity(a) {
  let value = 0;
  while (a) { value ^= a & 1; a >>>= 1; }
  return value;
}
function geometry(n) {
  const rows = [], edges = [], faces = [];
  const index = Array.from({length: n}, () => []);
  for (let i = 0; i < n; ++i) {
    const row = [];
    for (let x = 0; x < 2 ** n; ++x) if (!(x & (1 << i))) {
      const e = edges.length;
      index[i][x] = e;
      edges.push({x, i, p: parity(x)});
      row.push(e);
    }
    rows.push(row);
  }
  for (let i = 0; i < n; ++i) for (let j = i + 1; j < n; ++j) {
    for (let x = 0; x < 2 ** n; ++x) if (!(x & ((1 << i) | (1 << j)))) {
      faces.push([index[i][x], index[i][x ^ (1 << j)], index[j][x], index[j][x ^ (1 << i)]]);
    }
  }
  return {rows, edges, faces};
}
function physicalCheck(n) {
  const {rows, edges, faces} = geometry(n), N = edges.length, q = 2;
  const powers = Array.from({length: N}, (_, k) => 3 ** k);
  const allowed = new Uint8Array(3 ** N), balancedAllowed = new Uint8Array(3 ** N);
  const children = [];
  const bit = (t, e) => (t >>> e) & 1;
  for (let child = 0; child < 2 ** N; ++child) {
    const unmatched = rows.filter(row =>
      row.some(e => (bit(child, e) ^ edges[e].p) !== (bit(child, row[0]) ^ edges[row[0]].p)));
    if (unmatched.length > 1) continue;
    for (const face of faces) {
      const count = face.reduce((sum, e) => sum + bit(child, e), 0);
      verify(0 < count && count < 4, 'parity child face');
    }
    const balanced = rows.every(row => 2 * row.reduce((sum,e) => sum + bit(child,e),0) === row.length);
    const signature = powers.reduce((sum, w, e) => sum + w * bit(child,e),0);
    children.push({signature, balanced});
  }
  for (const a of children) for (const b of children) {
    allowed[a.signature+b.signature] = 1;
    if (a.balanced && b.balanced) balancedAllowed[a.signature+b.signature] = 1;
  }
  let feasible = 0, balanced = 0, realized = 0;
  for (let code = 0; code < allowed.length; ++code) {
    let remaining = code;
    const counts = edges.map(() => { const k = remaining % 3; remaining = (remaining - k) / 3; return k; });
    const adjusted = counts.map((v,e) => edges[e].p ? q-v : v);
    const offsets = rows.map(row => Math.min(...row.map(e => adjusted[e])));
    const ranges = rows.map((row,i) => Math.max(...row.map(e => adjusted[e])) - offsets[i]);
    const work = ranges.reduce((a,b) => a+b,0);
    const ok = work <= q;
    verify(ok === !!allowed[code], 'range criterion disagrees with physical enumeration');
    const totalBalanced = rows.every(row => 2*row.reduce((sum,e) => sum+counts[e],0) === q*row.length);
    verify((ok && totalBalanced) === !!balancedAllowed[code], 'balanced range criterion');
    if (!ok) continue;
    ++feasible;
    if (totalBalanced) ++balanced;
    const masks = Array(q).fill(0);
    let start = 0;
    for (let i = 0; i < n; ++i) {
      const fixed = Array.from({length:q},(_,k)=>k).filter(k=>k<start || k>=start+ranges[i]);
      let cursor = 0;
      for (const e of rows[i]) {
        let fixedOnes = 0;
        for (let t = 0; t < fixed.length; ++t) {
          const retained = (t < offsets[i] ? 1 : 0) ^ edges[e].p;
          masks[fixed[t]] |= retained << e;
          fixedOnes += retained;
        }
        const need = counts[e] - fixedOnes;
        verify(need >= 0 && need <= ranges[i], 'residual out of range');
        for (let j = 0; j < need; ++j) masks[start + (cursor++ % ranges[i])] |= 1 << e;
      }
      start += ranges[i];
    }
    for (let e = 0; e < N; ++e) verify(counts[e] === masks.reduce((a,t)=>a+bit(t,e),0), 'physical assignment');
    for (const mask of masks) {
      for (const face of faces) {
        const count = face.reduce((sum,e)=>sum+bit(mask,e),0);
        verify(count > 0 && count < 4, 'reconstructed signed face');
      }
      if (totalBalanced) for (const row of rows)
        verify(2*row.reduce((sum,e)=>sum+bit(mask,e),0) === row.length, 'cyclic slot distribution');
    }
    ++realized;
  }
  return {n, children: children.length, countVectors:allowed.length, feasible, balanced, realized};
}
function signedMoments() {
  let instances=0, conditionalSigns=0, symmetryChecks=0;
  for(let code=0;code<625;++code) {
    let mask=code;
    const a=Array.from({length:4},()=>{const k=mask%5;mask=(mask-k)/5;return k-2;});
    const total=a.reduce((sum,v)=>sum+Math.abs(v),0);
    if(!total)continue;
    ++instances;
    const P=new Map();
    let goodEven=0;
    for(let even=0;even<4;++even){
      const sign=(m,i)=>1-2*((m>>>i)&1);
      const l=[0,1].map(y=>a[y]*sign(even,0)+a[2+y]*sign(even,1));
      let goodMass=0;
      for(let y=0;y<2;++y) {
        const d=Math.abs(a[y])+Math.abs(a[y+2]),r2=a[y]**2+a[y+2]**2;
        if(r2 && 4*l[y]**2>=r2)goodMass+=d;
      }
      if(32*goodMass>=3*total)++goodEven;
      let e2=0,e4=0;
      const w=l[0]**2+l[1]**2;
      for(let odd=0;odd<4;++odd){
        const s=l[0]*sign(odd,0)+l[1]*sign(odd,1);
        P.set(s,1+(P.get(s)||0));e2+=s*s;e4+=s**4;++conditionalSigns;
      }
      verify(e2===4*w && e4<=12*w*w,'conditional second/fourth moment');
    }
    verify(32*goodEven>=3*4,'enough good-sign exposures');
    for(const [s,count] of P){verify(P.get(-s)===count,'negative tail symmetry');++symmetryChecks;}
  }
  return {instances,conditionalSigns,symmetryChecks};
}
function optimizedOddGauge(n) {
  const {rows,edges,faces}=geometry(n);
  const even=Array.from({length:2**n},(_,x)=>x).filter(x=>parity(x)===0);
  const odd=Array.from({length:2**n},(_,x)=>x).filter(x=>parity(x)===1);
  const means=Array(n).fill(0);
  let sumAbs=0;
  for(let word=0;word<2**n;++word){
    let sum=0;for(let i=0;i<n;++i)sum+=1-2*((word>>>i)&1);
    sumAbs+=Math.abs(sum);
  }
  const trials=2**even.length;
  for(let word=0;word<trials;++word){
    const signs=[];
    even.forEach((x,k)=>signs[x]=1-2*((word>>>k)&1));
    const base=(x,i)=>1-2*parity(x&((1<<i)-1));
    for(const x of odd) {
      let score=0;
      for(let i=0;i<n;++i)score+=base(x,i)*signs[x^(1<<i)];
      signs[x]=score<0?-1:1;
    }
    const values=edges.map(e=>base(e.x,e.i)*signs[e.x]*signs[e.x^(1<<e.i)]);
    for(const face of faces)verify(face.reduce((a,e)=>a*values[e],1)===-1,'gauge odd square');
    for(let i=0;i<n;++i)means[i]+=rows[i].reduce((a,e)=>a+values[e],0);
  }
  for(const numerator of means)verify(numerator*n*(2**n)===trials*rows[0].length*sumAbs,'directional expected bias');
  return {n,evenGaugeAssignments:trials,directionalSignedNumerators:means};
}
const receipt={physical:[physicalCheck(2),physicalCheck(3)],bipartite:signedMoments(),oddGauge:[2,3,4].map(optimizedOddGauge)};
console.log(JSON.stringify(receipt,null,2));
