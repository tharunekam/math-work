import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';

function auditFourthPower(anchors, emitFrame=()=>{}) {
 const N=2187,D=7,AA=new Uint16Array(N*N);for(let x=0;x<N;x++)for(let y=0;y<N;y++)AA[N*x+y]=(x+y)%3+3*AA[N*Math.floor(x/3)+Math.floor(y/3)];
 const add=(x,y)=>AA[N*x+y],neg=Array.from({length:N},(_,x)=>add(x,x)),sub=(x,y)=>add(x,neg[y]);
 const H=new Set([0]);for(const b of anchors){const old=[...H];for(const x of old){H.add(add(x,b));H.add(sub(x,b));}}
 if(H.size!==729)throw Error('Incorrect marked affine dimension.');
 const S=Array.from({length:27},(_,x)=>Array.from({length:27},(_,y)=>add(x,y)));
 const M=Array.from({length:27},()=>new Uint8Array(27));for(let x=0;x<27;x++)for(let y=0;y<27;y++){const c=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)c[i+j]+=Math.floor(x/3**i)%3*(Math.floor(y/3**j)%3);for(let i=4;i>=3;i--){c[i-2]+=c[i];c[i-3]+=2*c[i];}M[x][y]=c[0]%3+3*(c[1]%3)+9*(c[2]%3);}
 if(Array.from({length:26},(_,i)=>i+1).some(i=>new Set(M[i]).size!==27))throw Error('Not a field');
 const sq=Array.from({length:27},(_,x)=>M[x][x]),fro=Array.from({length:27},(_,x)=>M[sq[x]][x]);

 const fourth=sq.map(t=>sq[t]);const lastRoots=new Map();
 for(let e=0;e<3;e++)for(let lin=0;lin<27;lin++)for(let b=0;b<27;b++)for(let z=0;z<27;z++){
  const lhs=fourth[S[lin][M[e][z]]],rhs=S[b][M[e][fourth[z]]];
  if(lhs===rhs){const id=729*e+27*lin+b;if(!lastRoots.has(id))lastRoots.set(id,[]);lastRoots.get(id).push(z);}
 }
 const ds=[...H].filter(x=>x&&x<neg[x]).sort((a,b)=>a-b),merged=[],parallel=[],records=[];
 for(const h of ds){
  const q=x=>Math.min(x,add(x,h),sub(x,h)),P=anchors.map(q);if(new Set(P).size!==9){merged.push(h);continue;}
  const used=new Set();for(let i=1;i<P.length;i++)for(let j=0;j<i;j++){const d=sub(P[i],P[j]);used.add(Math.min(q(d),q(neg[d])));}
  if(used.size!==36){parallel.push(h);continue;}
  const coord=new Map([[0,0]]),basis=[];for(let i=0;i<P.length;i++)if(!coord.has(P[i])){const next=3**basis.length,old=[...coord];basis.push(i);for(const [x,c] of old){coord.set(q(add(x,P[i])),c+next);coord.set(q(sub(x,P[i])),c+2*next);}}
  if(basis.length!==5||coord.size!==243)throw Error('Incorrect rank-five preimage.');
  const relations=P.map((x,i)=>[x,i]).filter(([x,i])=>x&&!basis.includes(i)).map(([x])=>Array.from({length:5},(_,i)=>Math.floor(coord.get(x)/3**i)%3));
  if(relations.length!==3)throw Error('Missing projected anchor constraint.');
  const tuples=[],rawHits=[];
  for(let u=2;u<27;u++)for(let v=2;v<27;v++)if(v!==u)for(let w=2;w<27;w++)if(w!==u&&w!==v){
   const first=[1,u,v,w],quadratics=[];
   for(const c of relations){let lin=0,diagonal=0;for(let i=0;i<4;i++){lin=S[lin][M[c[i]][first[i]]];diagonal=S[diagonal][M[c[i]][fourth[first[i]]]];}
    const id=729*c[4]+27*lin+diagonal;
    quadratics.push(lastRoots.get(id)||[]);}
   quadratics.sort((a,b)=>a.length-b.length);
   for(const z of quadratics[0])if(z>1&&!first.includes(z)&&quadratics[1].includes(z)&&quadratics[2].includes(z)){
    const vals=[...first,z],ys=vals.map(a=>27*fourth[a]+a);
    let span=[0],full=true;for(const v of ys){if(span.includes(v)){full=false;break;}span=[...span,...span.map(a=>add(a,v)),...span.map(a=>sub(a,v))];}
    if(!full)continue;
    const digit=t=>t.reduce((r,a)=>27*r+a,0),id=digit(vals),fr=digit(vals.map(a=>fro[a])),fr2=digit(vals.map(a=>fro[fro[a]]));
    if(new Set([id,fr,fr2]).size!==3)throw Error('Non-free Frobenius orbit in rank five.');rawHits.push(id);
    if(id<fr&&id<fr2){tuples.push(vals);emitFrame(h,vals);}
   }
  }
  if(rawHits.length!==3*tuples.length)throw Error('Frobenius quotient inconsistent');
  records.push({kernel:h,basis_anchor_indices:basis,three_anchor_relations:relations,normalized_frames:tuples.length,unquotiented_frames:rawHits.length,
               first_frame:tuples[0]||null});
 }
 return {field_polynomial:'x^3-x+1, so x^3=x+2',anchors,span_size:H.size,kernels:ds.length,
          collapsed_anchor_kernels:merged,repeated_projective_difference_kernels:parallel,
          injective_sidon_kernel_count:records.length,records,
          surviving_kernels:records.filter(r=>r.normalized_frames).map(r=>[r.kernel,r.normalized_frames]),
          possible_complement_images:729-243};
}

function auditFourthTransverse(anchors, emitGraph=()=>{}) {
 const N=2187,D=7,AA=new Uint16Array(N*N);for(let x=0;x<N;x++)for(let y=0;y<N;y++)AA[N*x+y]=(x+y)%3+3*AA[N*Math.floor(x/3)+Math.floor(y/3)];
 const add=(x,y)=>AA[N*x+y],neg=Array.from({length:N},(_,x)=>add(x,x)),sub=(x,y)=>add(x,neg[y]);
 const H=new Set([0]);for(const b of anchors){const old=[...H];for(const x of old){H.add(add(x,b));H.add(sub(x,b));}}
 if(H.size!==729)throw Error('Incorrect marked affine dimension.');
 const S=Array.from({length:27},(_,x)=>Array.from({length:27},(_,y)=>add(x,y)));
 const M=Array.from({length:27},()=>new Uint8Array(27));for(let x=0;x<27;x++)for(let y=0;y<27;y++){const c=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)c[i+j]+=Math.floor(x/3**i)%3*(Math.floor(y/3**j)%3);for(let i=4;i>=3;i--){c[i-2]+=c[i];c[i-3]+=2*c[i];}M[x][y]=c[0]%3+3*(c[1]%3)+9*(c[2]%3);}
 if(Array.from({length:26},(_,i)=>i+1).some(i=>new Set(M[i]).size!==27))throw Error('Not a field');
 const sq=Array.from({length:27},(_,x)=>M[x][x]),fro=Array.from({length:27},(_,x)=>M[sq[x]][x]);

 const fourth=sq.map(t=>sq[t]);const lastRoots=new Map();
 for(let e=0;e<3;e++)for(let lin=0;lin<27;lin++)for(let b=0;b<27;b++)for(let z=0;z<27;z++){
  const lhs=fourth[S[lin][M[e][z]]],rhs=S[b][M[e][fourth[z]]];
  if(lhs===rhs){const id=729*e+27*lin+b;if(!lastRoots.has(id))lastRoots.set(id,[]);lastRoots.get(id).push(z);}
 }

 const coord=new Map([[0,0]]),basis=[];
 for(let i=0;i<anchors.length;i++)if(!coord.has(anchors[i])){
  const old=[...coord],next=3**basis.length;basis.push(i);
  for(const [x,c] of old){coord.set(add(x,anchors[i]),c+next);coord.set(sub(x,anchors[i]),c+2*next);}
 }
 if(basis.length!==6||coord.size!==729)throw Error('Anchor affine basis.');
 const deps=anchors.map((x,i)=>[x,i]).filter(([x,i])=>x&&!basis.includes(i))
  .map(([x])=>Array.from({length:6},(_,i)=>Math.floor(coord.get(x)/3**i)%3));
 if(deps.length!==2)throw Error('Incorrect affine dependencies.');
 const decode=Array.from({length:729});for(const [x,c] of coord)decode[c]=x;
 const imgs=[],graphs=new Set();let raw=0,normalized=0;
 const lex=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;};
 const orbit=vals=>[vals,vals.map(t=>fro[t]),vals.map(t=>fro[fro[t]])].sort(lex);
 function accept(vals){
  const out=[0];let pow=1;
  for(const u of vals){const t=u+27*fourth[u];if(out.includes(t))return;
   for(let j=0;j<pow;j++){out[j+pow]=add(out[j],t);out[j+2*pow]=sub(out[j],t);}pow*=3;}
  raw++;if(lex(vals,orbit(vals)[0]))return;normalized++;
  const block=out.flatMap((y,c)=>fourth[y%27]===Math.floor(y/27)?[decode[c]]:[]).sort((a,b)=>a-b);
  if(block.length!==27||!anchors.every(x=>block.includes(x)))throw Error('Wrong transverse block.');
  const key=block.join(',');if(!graphs.has(key)){graphs.add(key);emitGraph(block);}
 }
 function rec(vals,lin,dia){
  const i=vals.length;if(i===5){
   const roots=deps.map((r,j)=>lastRoots.get(729*r[5]+27*lin[j]+dia[j])||[]);
   for(const z of roots[0])if(z&& !vals.includes(z)&&roots[1].includes(z))accept([...vals,z]);
   return;
  }
  for(let x=2;x<27;x++)if(!vals.includes(x))rec([...vals,x],deps.map((r,j)=>S[lin[j]][M[r[i]][x]]),deps.map((r,j)=>S[dia[j]][M[r[i]][fourth[x]]]));
 }
 rec([1],deps.map(r=>r[0]),deps.map(r=>r[0]));
 return {basis_anchor_indices:basis,relations:deps,raw_normalized_first:raw,normalized_frobenius:normalized,distinct_graphs:graphs.size};
}

function convertFrames(frames) {
  // x maps to -x from the source polynomial to the target polynomial.
  const change = v => v % 3 + 3 * ((3 - Math.floor(v / 3) % 3) % 3) + 9 * Math.floor(v / 9);
  // In the target field x³ = x+1 and x⁶ = x²+2x+1.
  const cube = v => {
    const a = v % 3, b = Math.floor(v / 3) % 3, c = Math.floor(v / 9);
    return (a + b + c) % 3 + 3 * ((b + 2*c) % 3) + 9*c;
  };
  const cmp = (a,b) => {for(let i=0;i<a.length;i++) if(a[i]!==b[i]) return a[i]-b[i]; return 0;};
  const normalized = frames.map(([kernel,source]) => {
    const a = source.map(change), b = a.map(cube), c = b.map(cube);
    return [kernel,...[a,b,c].sort(cmp)[0].slice(1)];
  }).sort(cmp);
  const bytes = new Uint8Array(6*normalized.length);
  normalized.forEach(([h,...u],i)=>bytes.set([h & 255,h>>>8,...u],6*i));
  return bytes;
}

function packGraphs(rows) {
 rows.sort((a,b)=>{for(let j=0;j<27;j++)if(a[j]!==b[j])return a[j]-b[j];return 0;});
 const bytes=Buffer.alloc(54*rows.length);
 rows.forEach((r,i)=>r.forEach((v,j)=>bytes.writeUInt16LE(v,54*i+2*j)));
 return bytes;
}
const cert=JSON.parse(readFileSync(new URL('./fourth-power-frames.json',import.meta.url)));
const frames=[],graphs=[],sha=x=>createHash('sha256').update(x).digest('hex');
assert.deepEqual(auditFourthPower(cert.rank_five.anchors,(h,u)=>frames.push([h,u])),cert.rank_five);
const f=convertFrames(frames);assert.equal(sha(f),cert.rank_five_sha256);
assert.deepEqual(Buffer.from(f), Buffer.from(cert.rank_five_target_base64,'base64'));
assert.deepEqual(auditFourthTransverse(cert.rank_five.anchors,b=>graphs.push(b)),cert.rank_six);
assert.equal(sha(packGraphs(graphs)),cert.physical_graphs_sha256);
console.log(JSON.stringify({rank_five:frames.length,rank_six:graphs.length,rank_five_sha256:sha(f),physical_graphs_sha256:cert.physical_graphs_sha256}));
