#!/usr/bin/env node
"use strict";
function literalAdj(i,j) {
 if(i<8&&j<8){const d=(j+8-i)%8;return 3<=d&&d<=5;}
 if(j<8)return literalAdj(j,i);
 if(i<8){const q=j-8;return([0,3].includes(q)&&i<3)||([1,4].includes(q)&&3<=i&&i<6)||([2,5].includes(q)&&6<=i);}
 const a=i-8,b=j-8;return(a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(a===6&&[0,2,4,7].includes(b))||(b===6&&[0,2,4,7].includes(a))||(a===7&&[1,3,5,6].includes(b))||(b===7&&[1,3,5,6].includes(a));
}
function checkMomentCell(data,priorBank) {
 const ok=(b,msg)=>{if(!b)throw Error(msg);},ix=Array.from({length:16},(_,i)=>i),edges=[];
 for(const i of ix)for(let j=i+1;j<16;j++)if(literalAdj(i,j))edges.push([i,j]);
 const m=data.mask,j=data.pivot,cm=65535^m^(1<<j),d0=BigInt(data.polygon_denominator),P=data.polygon_vertices.map(p=>p.map(BigInt));
 ok(m===35192&&j===7&&d0===325n,"expected fixed case");
 const E=edges.filter(([a,b])=>((m|(1<<j))>>a&1)&&((m|(1<<j))>>b&1));
 ok(JSON.stringify(E)===JSON.stringify([[3,6],[3,7],[4,7],[11,15]]),"induced edge identity");
 // Formal variables twice f_i, represented as affine forms in (1,w_0,...,w_15).
 const fresh=()=>Array(17).fill(0n),unit=fresh();unit[0]=1n;
 const F=ix.map(i=>{const f=fresh();if(m>>i&1)f[i+1]=2n;else if(i===j){f[0]=1n;for(const k of ix)if(m>>k&1)f[k+1]=-2n;}return f;});
 const add=(...ls)=>ls.reduce((a,v)=>a.map((x,i)=>x+v[i]),fresh());
 const neg=a=>a.map(x=>-x),L=add(F[3],F[4]),R=add(F[6],F[7]),h=F[11],k=F[15],A=add(L,R),B=add(h,k);
 const poly=Array(289).fill(0n);function prod(a,b,c){for(let i=0;i<17;i++)for(let j=0;j<17;j++)poly[Math.min(i,j)*17+Math.max(i,j)]+=c*a[i]*b[j];}
 // Verify a^2+b^2-2Q = (L-R)^2+(h-k)^2+4*w4*w6, with forms doubled.
 prod(A,A,1n);prod(B,B,1n);
 for(const[u,v]of edges)prod(F[u],F[v],-4n);
 prod(add(L,neg(R)),add(L,neg(R)),-1n);prod(add(h,neg(k)),add(h,neg(k)),-1n);prod(F[4],F[6],-4n);
 ok(poly.every(x=>x===0n),"symbolic graph square identity");
 const cross=(p,q)=>p[0]*q[1]-p[1]*q[0],dot2=(p,q)=>p[0]*q[0]+p[1]*q[1];
 ok(P[0][0]===0n&&P[0][1]===0n&&P.length===10,"fixed fan");
 for(let i=0;i<P.length;i++){const a=P[i],b=P[(i+1)%P.length],dir=[b[0]-a[0],b[1]-a[1]];
  for(const c of P)ok(cross(dir,[c[0]-a[0],c[1]-a[1]])>=0n,"polygon orientation/convexity");}
 let coefficients=0;
 for(let i=1;i<P.length-1;i++){const q=[P[0],P[i],P[i+1]];ok(cross(P[i],P[i+1])>0n,"degenerate fan");
  for(const a of q)for(const b of q){ok(2n*d0*d0-25n*dot2(a,b)>=0n,"negative lifted Bernstein coefficient");coefficients++;}}
 const ind=[];for(let M=0;M<65536;M++)if(edges.every(([a,b])=>(M&((1<<a)|(1<<b)))!==((1<<a)|(1<<b))))ind.push(M);
 const C=[];for(let M=0;M<65536;M++){const ids=ix.filter(i=>M>>i&1);if(ids.length!==5||!ids.every(i=>ids.filter(j=>literalAdj(i,j)).length===2))continue;let good=0;for(const i of ix)if(ids.filter(j=>literalAdj(i,j)).length===2)good|=1<<i;C.push([65535^good,good^M]);}
 const mass=(a,M)=>a.reduce((s,v,i)=>s+(M>>i&1?v:0n),0n),fill=(a,d,M)=>{const r=d/2n-mass(a,M);return a.map((v,i)=>M>>i&1?v:i===j?r:0n);};
 const Bgraph=(a,b)=>edges.reduce((s,[i,j])=>s+a[i]*b[j]+a[j]*b[i],0n);
 const N10=ix.reduce((s,i)=>s+(literalAdj(10,i)?1<<i:0),0);
 function endpoints(a,d){ok(d>0n&&d%2n===0n&&a.length===16&&a.every(v=>v>0n)&&mass(a,65535)===d,"endpoint normalization");
  ok(ind.every(M=>5n*mass(a,M)<2n*d)&&2n*mass(a,255)<=d&&mass(a,38144)<=mass(a,27136),"endpoint alpha/core/balance");
  ok(a.every(v=>80n*v<17n*d)&&40000n*mass(a,N10)>13601n*d&&25n*Bgraph(a,a)>4n*d*d,"endpoint residual conditions");
  ok(C.every(([e,t])=>25n*(3n*mass(a,e)+2n*mass(a,t))>2n*d),"endpoint C5 exclusion");
  const f=fill(a,d,m);ok(f.every((v,i)=>v>=0n&&v<=a[i])&&mass(f,65535)===d/2n,"endpoint mask feasibility");
  const av=f[3]+f[4]+f[6]+f[7],bv=f[11]+f[15];
  for(let i=0;i<P.length;i++){const u=P[i],v=P[(i+1)%P.length];ok(cross([v[0]-u[0],v[1]-u[1]],[d0*av-d*u[0],d0*bv-d*u[1]])>=0n,"endpoint not in polygon");}
  ok(25n*Bgraph(f,f)<=d*d,"actual endpoint mask exceeds threshold");
  return f;
 }
 const au=data.anchor.numerators.map(BigInt),ad=BigInt(data.anchor.denominator);endpoints(au,ad);
 if(priorBank)ok(priorBank.cells.every(c=>c.rows.some(r=>r.a.reduce((s,x,i)=>s+BigInt(x)*au[i],0n)>BigInt(r.b)*ad)),"anchor not outside all prior cells");
 const X=data.plain_rlt_cross_witness,u=X.positive.map(BigInt),v=X.negative.map(BigInt),d=BigInt(X.denominator);
 const fu=endpoints(u,d),fv=endpoints(v,d),gu=fill(u,d,cm),gv=fill(v,d,cm);
 const qi=Bgraph(fu,fv),qj=Bgraph(gu,gv),qw=Bgraph(u,v),den=d*d;
 ok(25n*qi>den&&25n*qj>den&&25n*(qi+qj)>2n*den&&25n*qw>4n*den,"cross lift sign check");
 ok(u[0]!==v[0],"rank-one diagonal witness");
 const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b),rat=(a,b)=>{const g=gcd(a,b);return String(a/g)+"/"+String(b/g);};
 return{polygon_triangles:P.length-2,nonnegative_exact_Bernstein_entries:coefficients,symbolic_graph_identity:true,anchor_outside_prior_cells:priorBank?priorBank.cells.length:null,relaxed_cross_Q_I:rat(qi,den),relaxed_cross_Q_J:rat(qj,den),relaxed_pair:rat(qi+qj,den),relaxed_total_Q:rat(qw,den),mean_square_minus_Z00:rat((u[0]-v[0])**2n,4n*den),actual_Q_I_at_positive:rat(Bgraph(fu,fu),den),actual_Q_I_at_negative:rat(Bgraph(fv,fv),den),conclusion:"All actual weights in the polygon cell have Q_I<=1/25. The explicit symmetrized cross lift satisfies the linear RLT constraints from any linear inequalities valid at both endpoints, but violates diagonal PSD and passes bad-energy thresholds for this specified mask pair. It does not assert hobs for all masks or demonstrate any genuine counterexample.",global_cover:false,lean_checked:false};
}
const fs=require("node:fs");
if(!process.argv[2])throw Error("Usage: node verify_component_cell.js component_cell.json [mask_cells_114.json]");
const data=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),prior=process.argv[3]?JSON.parse(fs.readFileSync(process.argv[3],"utf8")):null;
process.stdout.write(JSON.stringify(checkMomentCell(data,prior),null,2)+"\n");
