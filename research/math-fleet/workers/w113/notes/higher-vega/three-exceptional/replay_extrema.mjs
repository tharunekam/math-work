import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';

const read = name => readFileSync(new URL(name, import.meta.url));
const sha = bytes => createHash('sha256').update(bytes).digest('hex');

function auditTetrahedra(rows) {
  const edges = [];
  function adjacent(u, v) {
    if (u > v) return adjacent(v, u);
    if (u === v) return false;
    if (v < 8) return 3 <= v - u && v - u <= 5;
    if (u < 8) return v < 14 && Math.floor(u / 3) === (v - 8) % 3;
    if (v < 14) return v - u === 1 || v - u === 5;
    if (u < 14) return (u - 8) % 2 === v - 14;
    return u === 14 && v === 15;
  }
  for (let u = 0; u < 16; u++)
    for (let v = u+1; v < 16; v++)
      if (adjacent(u, v)) edges.push([u,v]);
  if (edges.length !== 41) throw Error('Original graph mismatch');

  const gcd = (a, b) => b ? gcd(b, a % b) : a;
  const sum = xs => xs.reduce((x, y) => x + y, 0);
  const uniform = m => Array.from({length: 16}, (_, i) => (m >> i) & 1);
  const permutations = xs => xs.length === 0 ? [[]] : xs.flatMap(
    x => permutations(xs.filter(y => y !== x)).map(rest => [x, ...rest]));
  const orders = permutations([0,1,2,3]);

  function midpoint(a, b) {
    const da = sum(a), db = sum(b);
    const w = a.map((x, i) => x*db + b[i]*da);
    const g = w.reduce(gcd, 0);
    return w.map(x => x/g);
  }
  function half(w, code) {
    if (!Number.isSafeInteger(code) || code<0 || code>65535*17+16) throw Error('Invalid policy word');
    const mask = Math.floor(code/17), pivot = code%17-1;
    const x = w.map((a, i) => (mask>>i)&1 ? 2*a : 0);
    if (x.some((a, i) => (mask>>i)&1 && a === 0)) throw Error('Inactive full vertex');
    const residue = sum(w)-sum(x);
    if (pivot === -1) {
      if (residue !== 0) throw Error('Inexact half mass');
    } else {
      if ((mask>>pivot)&1 || residue<=0 || residue>=2*w[pivot]) throw Error('Infeasible pivot');
      x[pivot] = residue;
    }
    if (sum(x)!==sum(w) || x.some((a,i)=>a<0 || a>2*w[i])) throw Error('Invalid physical half');
    return [x, 2*sum(w)];
  }
  function det(a) {
    if (a.length===0) return 1n;
    if (a.length===1) return a[0][0];
    let total=0n;
    for (let j=0; j<a.length; j++) {
      const minor=a.slice(1).map(row=>row.filter((_,col)=>col!==j));
      total+=(j%2 ? -1n : 1n)*a[0][j]*det(minor);
    }
    return total;
  }

  let bound=[0n,1n], maximizing, leaves=0, splits=0, depth=0;
  const seen=new Set();
  function checkValue(n,q,row) {
    if (q<=0n || 50n*n>=q) throw Error('Non-strict upper bound on '+row);
    if (n*bound[1]>q*bound[0]) {
      bound=[n,q];
      maximizing=row;
    }
  }
  function checkLeaf(capacities, words, level, row) {
    if (words.length!==4) throw Error('Invalid corner count');
    const halfs=capacities.map((w,i)=>half(w,words[i]));
    const den=halfs.reduce((d,[,b])=>d/gcd(d,b)*b,1);
    if (!Number.isSafeInteger(den) || halfs.some(([,b])=>den%b!==0)) throw Error('Inexact common scale');
    const xs=halfs.map(([x,b])=>x.map(v=>BigInt(v)*BigInt(den/b)));
    const matrix=xs.map(x=>xs.map(y=>edges.reduce((s,[u,v])=>s+x[u]*y[v]+x[v]*y[u],0n)));
    const normal=2n*BigInt(den)**2n;
    leaves++;
    depth=Math.max(depth,level);
    for (let mask=1; mask<16; mask++) {
      const face=[0,1,2,3].filter(i=>(mask>>i)&1);
      const k=face.pop(), last=matrix[k][k];
      if (face.length===0) { checkValue(last,normal,row); continue; }
      const g=face.map(i=>matrix[i][k]-last);
      const h=face.map(i=>face.map(j=>matrix[i][j]-matrix[i][k]-matrix[j][k]+last));
      // A maximum on a flat direction also occurs on a proper face.
      let negative=true;
      for (let n=1; n<=face.length; n++) {
        const minor=h.slice(0,n).map(r=>r.slice(0,n));
        if ((n%2 ? -1n : 1n)*det(minor)<=0n) {negative=false;break;}
      }
      if (!negative) continue;
      const signed=det(h), sign=signed<0n ? -1n : 1n, base=sign*signed;
      const point=face.map((_,j)=>sign*det(h.map((r,i)=>r.map((a,col)=>col===j ? -g[i] : a))));
      if (point.some(x=>x<=0n) || point.reduce((s,x)=>s+x,0n)>=base) continue;
      const value=last*base+point.reduce((s,x,i)=>s+x*g[i],0n);
      checkValue(value,base*normal,row);
    }
  }
  function walk(v,z,level,row) {
    if (z[0]!=='s') {
      checkLeaf(v,z[0]==='h' ? z.slice(1) : z,level,row);
      return;
    }
    const [_,i,j,l,r]=z;
    if (z.length!==5 || !Number.isInteger(i) || !Number.isInteger(j) || i<0 || j>3 || i>=j)
      throw Error('Invalid split');
    const m=midpoint(v[i],v[j]), other=[0,1,2,3].filter(a=>a!==i && a!==j).map(a=>v[a]);
    splits++;
    walk([v[i],m,...other],l,level+1,row);
    walk([m,v[j],...other],r,level+1,row);
  }
  for (const row of rows) {
    const [u,v,w,h]=row, names=row.slice(0,4);
    if (![u,v,w,h].every(Number.isInteger) || !(0<=u && u<v && v<w && w<16) || !orders[h] || seen.has(names.join(',')))
      throw Error('Duplicate or invalid tetrahedron');
    seen.add(names.join(','));
    const groups=[65535^(1<<u)^(1<<v)^(1<<w),1<<u,1<<v,1<<w];
    let mask=0;
    const capacities=orders[h].map(i=>{mask|=groups[i];return uniform(mask);});
    walk(capacities,row.length===5 ? row[4] : row.slice(4),0,names);
  }
  const g=gcd(bound[0],bound[1]);
  return {orders:rows.length,terminal_tetrahedra:leaves,bisections:splits,depth,
          original_edges:edges.length,maximum:[String(bound[0]/g),String(bound[1]/g)],maximizing};
}

const manifest = JSON.parse(read('manifest.json'));
if (sha(read(manifest.original_graph.file)) !== manifest.original_graph.lean_sha256)
  throw Error('Original physical Lean source hash mismatch');
const rows = [];
for (const part of manifest.parts) {
  const raw = read(part.name);
  if (sha(raw) !== part.sha256) throw Error('Certificate hash mismatch for '+part.name);
  const chunk = JSON.parse(raw);
  if (chunk.length !== part.rows) throw Error('Wrong number of sectors in '+part.name);
  rows.push(...chunk);
}
if (rows.length !== 560*24) throw Error('Incomplete physical triple and ordering list');
const result = auditTetrahedra(rows);
if (result.orders!==manifest.orders || result.terminal_tetrahedra!==manifest.terminal_tetrahedra ||
    result.bisections!==manifest.bisections || result.depth!==manifest.maximum_depth ||
    result.maximum.join('/')!==manifest.bound.join('/')) throw Error('Replay result mismatch');
console.log(JSON.stringify(result, null, 2));
