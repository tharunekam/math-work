#!/usr/bin/env node
"use strict";
const fs = require("node:fs");
const path = require("node:path");
function computeModel(b,c) {
 const n=b.length, range=Array.from({length:n},(_,i)=>i);
 const matrix=f=>range.map(i=>range.map(j=>f(i,j)));
 const mul=(A,B)=>matrix((i,j)=>range.reduce((s,k)=>s+A[i][k]*B[k][j],0));
 const transpose=A=>matrix((i,j)=>A[j][i]);
 const must=(v,m)=>{if(!v)throw Error(m)};
 must(n===35&&c.length===n,"wrong dimension");
 must(new Set(b).size===n&&new Set(c).size===n,"not permutations");
 const B=matrix((i,j)=>Number(j===i)+Number(j===b[i])+Number(j===c[i]));
 must(B.flat().every(x=>x===0||x===1),"incidence is not binary");
 for(const M of [B,transpose(B)]) must(M.every(row=>row.reduce((a,x)=>a+x,0)===3),"not 3-regular");
 const C=mul(B,transpose(B)).map((row,i)=>row.map((v,j)=>v-3*Number(i===j)));
 const Cp=mul(transpose(B),B).map((row,i)=>row.map((v,j)=>v-3*Number(i===j)));
 function distant(A) {
  must(A.flat().every(x=>x===0||x===1),"collinearity is not binary");
  must(A.every(row=>row.reduce((a,x)=>a+x,0)===6),"collinearity is not 6-regular");
  const A2=mul(A,A);
  must(range.every(i=>range.every(j=>i===j?A2[i][j]===6:(A2[i][j]===0||A2[i][j]===1))),"girth condition failed");
  const D=matrix((i,j)=>1+5*Number(i===j)-A2[i][j]);
  must(D.flat().every(x=>x===0||x===1),"distant relation is not binary");
  must(D.every(row=>row.reduce((a,x)=>a+x,0)===4),"distant relation is not 4-regular");
  return D;
 }
 const D=distant(C),Dp=distant(Cp);
 const induced=(A,R)=>range.map(i=>range.reduce((s,u)=>s+range.reduce((t,v)=>t+Number(u<v)*R[i][u]*R[i][v]*A[u][v],0),0));
 const point=induced(C,D),line=induced(Cp,Dp),E=mul(mul(D,B),Dp),roots=[];
 for(const p of range) {
  const lines=range.filter(l=>B[p][l]===1);
  must(lines.reduce((s,l)=>s+E[p][l],0)===12+2*point[p],"point root moment identity failed");
  for(const l of lines)roots.push({point:p,line:l,e:E[p][l]});
 }
 for(const l of range) must(range.reduce((s,p)=>s+B[p][l]*E[p][l],0)===12+2*line[l],"dual root moment identity failed");
 const histogram=xs=>Object.fromEntries([...new Set(xs)].sort((a,b)=>a-b).map(v=>[v,xs.filter(x=>x===v).length]));
 const rootMax=Math.max(...roots.map(x=>x.e));
 return {
 point_distant_edges:histogram(point),line_distant_edges:histogram(line),
 point_max:Math.max(...point),line_max:Math.max(...line),
 root_edge_counts:histogram(roots.map(x=>x.e)),root_max:rootMax,
 max_root:roots.find(x=>x.e===rootMax),
 checks:{dimension:n,incidence_edges:roots.length,binary_3_regular_incidence:true,
 collinearity_6_regular:true,square_off_diagonal_binary:true,distance_4_regular:true,
 point_root_moment_identities:35,dual_root_moment_identities:35}
 };
}
const receipt = JSON.parse(fs.readFileSync(process.argv[2] || path.join(__dirname, "model-root-counts.json"), "utf8"));
for (const model of receipt.models) {
 const actual = computeModel(model.b,model.c);
 for (const key of Object.keys(actual)) if (JSON.stringify(actual[key]) !== JSON.stringify(model[key])) throw Error("Mismatch in model " + model.model + ": " + key);
 console.log(JSON.stringify({model:model.model,...actual}));
}
