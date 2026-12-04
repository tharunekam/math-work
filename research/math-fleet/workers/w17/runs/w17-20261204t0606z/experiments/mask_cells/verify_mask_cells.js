#!/usr/bin/env node
"use strict";
// Independent exact checker. Does not import the generator or optimize anything.
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}
function exactCellRows(mask,j,caps,oriented,D=10000) {
 const im=Array.from({length:16},(_,i)=>(mask>>i)&1),zero=()=>Array(16).fill(0);
 const rows=[{tag:'mask_mass',a:im.map(x=>2*x),b:1},{tag:'pivot_capacity',a:im.map((x,i)=>-2*x-(i===j?2:0)),b:-1}];
 const map=new Map(caps);
 for(const[k,u]of caps){const a=zero();if(k===j){for(let i=0;i<16;i++)a[i]=-2*D*im[i];rows.push({tag:'pivot_upper',a,b:2*u-D});}else{a[k]=D;rows.push({tag:'weight_upper',a,b:u});}}
 const a=zero();let con=0;
 for(const[s,t]of oriented){const v=25*map.get(s);if(t===j){con+=v;for(let i=0;i<16;i++)a[i]-=2*v*im[i];}else a[t]+=2*v;}
 rows.push({tag:'energy_upper',a,b:D-con});return rows;
}
function verifyCellFile(obj) {
 const assert=(ok,msg)=>{if(!ok)throw Error(msg);};
 assert(obj.format==="vega-mask-polyhedral-certificates-v1","unrecognized format");
 const D=BigInt(obj.cap_denominator);assert(D===10000n,"cap fixed denominator mismatch");
 const ix=Array.from({length:16},(_,i)=>i),edges=[];
 for(const i of ix){assert(!literalAdj(i,i),"loop");for(const j of ix)assert(literalAdj(i,j)===literalAdj(j,i),"asymmetry");for(let j=i+1;j<16;j++)if(literalAdj(i,j))edges.push([i,j]);}
 assert(edges.length===41,"wrong edge count");
 const independent=[];for(let m=0;m<65536;m++)if(edges.every(([i,j])=>(m&((1<<i)|(1<<j)))!==((1<<i)|(1<<j))))independent.push(m);
 const neighbor=ix.map(i=>ix.reduce((s,j)=>s+(literalAdj(i,j)?1<<j:0),0));
 const C=[];for(let m=0;m<65536;m++){const id=ix.filter(i=>m>>i&1);if(id.length!==5||!id.every(i=>id.filter(j=>literalAdj(i,j)).length===2))continue;let good=0;for(const i of ix)if(id.filter(j=>literalAdj(i,j)).length===2)good|=1<<i;C.push({bad:65535^good,twin:good^m});}
 assert(C.length===158,"wrong C5 count");
 const zero=()=>Array(17).fill(0n),zeroPoly=()=>Array(17*17).fill(0n);
 const addProd=(poly,a,b,coef)=>{for(let i=0;i<17;i++)for(let j=0;j<17;j++)poly[Math.min(i,j)*17+Math.max(i,j)]+=coef*a[i]*b[j];};
 const one=zero();one[0]=1n;
 let withWitness=0;const ids=new Set();
 for(const cell of obj.cells){
  assert(!ids.has(cell.id),"duplicate ID");ids.add(cell.id);
  const m=cell.mask,j=cell.pivot,cap=new Map(cell.caps.map(([i,n])=>[i,BigInt(n)]));
  assert(Number.isInteger(m)&&m>=0&&m<65536&&Number.isInteger(j)&&j>=0&&j<16&&!(m>>j&1),"mask/pivot");
  const supp=m|(1<<j),selected=edges.filter(([a,b])=>(supp>>a&1)&&(supp>>b&1));
  const key=(a,b)=>Math.min(a,b)+":"+Math.max(a,b);
  assert(cap.size===cell.caps.length&&cell.caps.every(([k,u])=>ix.includes(k)&&((supp>>k)&1)&&Number.isSafeInteger(u)&&u>=0),"caps");
  const oriented=new Set();for(const [u,v] of cell.oriented){assert(cap.has(u)&&u!==v&&literalAdj(u,v)&&(supp>>u&1)&&(supp>>v&1),"oriented edge hypothesis");const h=key(u,v);assert(!oriented.has(h),"duplicate edge");oriented.add(h);}
  assert(oriented.size===selected.length&&selected.every(([a,b])=>oriented.has(key(a,b))),"induced edges must each occur once");
  // F_k represents 2 times the actual filled amount as an affine polynomial
  // in 1,w_0,...,w_15. Every coefficient calculation below is exact BigInt.
  const F=ix.map(k=>{const u=zero();if(m>>k&1)u[k+1]=2n;else if(k===j){u[0]=1n;for(const i of ix)if(m>>i&1)u[i+1]=-2n;}return u;});
  const upper=zero();for(const [u,v]of cell.oriented)for(let i=0;i<17;i++)upper[i]+=cap.get(u)*F[v][i];
  // Compare 2D*(L-Q) against sum( (2cap_u - D F_u) F_v ).
  const left=zeroPoly(),right=zeroPoly();
  addProd(left,upper,one,2n);
  for(const[a,b]of edges)addProd(left,F[a],F[b],-D);
  for(const[u,v]of cell.oriented){const d=F[u].map(x=>-D*x);d[0]+=2n*cap.get(u);addProd(right,d,F[v],1n);}
  assert(left.every((x,i)=>x===right[i]),"quadratic coefficient identity");
  const expected=[];
  const row=(tag,aa,bb)=>({tag,a:aa.map(String),b:String(bb)});
  const im=ix.map(i=>BigInt((m>>i)&1));
  expected.push(row('mask_mass',im.map(x=>2n*x),1n),row('pivot_capacity',im.map((x,i)=>-2n*x-(i===j?2n:0n)),-1n));
  for(const [k,num]of cell.caps){const kk=F[k].slice(),u=BigInt(num);if(k===j)expected.push(row('pivot_upper',kk.slice(1).map(x=>D*x),2n*u-D*kk[0]));else{const aa=ix.map(i=>i===k?D:0n);expected.push(row('weight_upper',aa,u));}}
  expected.push(row('energy_upper',upper.slice(1).map(x=>25n*x),D-25n*upper[0]));
  const got=cell.rows.map(r=>row(r.tag,r.a.map(x=>BigInt(x)),BigInt(r.b)));
  assert(JSON.stringify(got)===JSON.stringify(expected),"the emitted inequalities differ from exact proof hypotheses");
  if(cell.witness){const w=cell.witness.numerators.map(BigInt),d=BigInt(cell.witness.denominator),mass=mask=>ix.reduce((s,i)=>s+(mask>>i&1?w[i]:0n),0n);
   assert(w.length===16&&d>0n&&w.every(v=>v>0n)&&mass(65535)===d,"witness positivity/normalization");
   assert(independent.every(M=>5n*mass(M)<2n*d)&&2n*mass(255)<=d&&mass(38144)<=mass(27136),"witness H1 domain");
   assert(w.every(v=>80n*v<17n*d)&&neighbor.some(M=>40000n*mass(M)>13601n*d),"witness bound residual");
   assert(25n*2n*edges.reduce((s,[a,b])=>s+w[a]*w[b],0n)>4n*d*d,"witness total Q");
   assert(C.every(C=>25n*(3n*mass(C.bad)+2n*mass(C.twin))>2n*d),"witness outside tested C5 region");
   assert(cell.rows.every(r=>r.a.reduce((s,x,i)=>s+BigInt(x)*w[i],0n)<=BigInt(r.b)*d),"witness does not satisfy certificate");
   withWitness++;
  }
 }
 return{checked_cells:obj.cells.length,exact_rational_witnesses:withWitness,edges:41,independent_sets:independent.length,induced_cycles:C.length,result:"Each stated conditional fixed-mask cell is valid by an exact polynomial identity and nonnegative products.",global_cover:false,lean_checked:false};
}
const fs=require("node:fs");
if(!process.argv[2])throw Error("Usage: node verify_mask_cells.js mask_cells.json");
const result=verifyCellFile(JSON.parse(fs.readFileSync(process.argv[2],"utf8")));
process.stdout.write(JSON.stringify(result,null,2)+"\n");
