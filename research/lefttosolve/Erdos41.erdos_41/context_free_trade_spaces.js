"use strict";

const directions = [[1,0,0],[1,1,0],[1,2,0],[1,2,1],[1,2,2],[2,2,2]];
const permutations = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
function sub(a,b) { return a.map((x,i)=>x-b[i]); }
function combine(rows,weights) {
  return rows[0].map((_,j)=>rows.reduce((x,row,i)=>x+weights[i]*row[j],0));
}
function gcd(a,b) { return b ? gcd(b,a%b) : Math.abs(a); }
function project(d,point) { return combine(point,directions[d]); }
function eliminate(row,basis) {
  let u=row.slice();
  for (let i=0;i<u.length;i++) {
    if (!u[i]) continue;
    if (!basis[i]) return [i,u];
    const w=basis[i], m=u[i], n=w[i];
    u=u.map((x,j)=>n*x-m*w[j]);
    if (!u.every(Number.isSafeInteger)) throw Error("inexact row reduction");
    const factor=u.reduce((a,x)=>gcd(a,x),0)||1;
    u=u.map(x=>x/factor);
  }
  return [-1,u];
}
function basis(rows) {
  const result=[];
  for (const row of rows) {
    const [i,reduced]=eliminate(row,result);
    if (i>=0) result[i]=reduced;
  }
  return result;
}
function same(a,b,space) {
  return a.every((row,j)=>eliminate(sub(row,b[j]),space)[0]<0);
}
function geometry() {
  const unit=k=>Array.from({length:9},(_,i)=>+(i===k));
  const L=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>unit(3*i+j)));
  let crossed=0;
  const nontrivial={}, constantProjection={}, repeatedWithoutCross=[];
  for (let index=0;index<6**5;index++) {
    let n=index;
    const pi=[permutations[0]];
    for (let d=1;d<6;d++) { pi.push(permutations[n%6]);n=Math.floor(n/6); }
    const R=L.map((_,i)=>{
      const x=L[i][0],y=sub(project(1,L[pi[1][i]]),x);
      const z=combine([project(3,L[pi[3][i]]),x,y],[1,-1,-2]);
      return [x,y,z];
    });
    const rows=[];
    for (const d of [2,4,5]) for(let i=0;i<3;i++)
      rows.push(sub(project(d,R[i]),project(d,L[pi[d][i]])));
    const S=basis(rows);
    const hasCross=U=>L.some(a=>R.some(b=>same(a,b,U)));
    if (hasCross(S)) { crossed++; continue; }
    const dimension=9-S.filter(Boolean).length;
    nontrivial[dimension]=(nontrivial[dimension]||0)+1;
    const flags=directions.map((_,d)=>L.every(a=>
      eliminate(sub(project(d,a),project(d,L[0])),S)[0]<0) ? 1 : 0).join("");
    constantProjection[flags]=(constantProjection[flags]||0)+1;
    for (const [side,points] of [["left",L],["right",R]]) {
      for(let i=0;i<3;i++) for(let j=i+1;j<3;j++) {
        const extra=points[i].map((row,d)=>sub(row,points[j][d]));
        const U=basis(rows.concat(extra));
        if (!hasCross(U)) repeatedWithoutCross.push({index,side,i,j});
      }
    }
  }
  return {systems:6**5, forced_shared_vertex:crossed, disjoint_by_dimension:nontrivial,
          constant_projection_patterns:constantProjection,
          repeated_vertex_specializations_without_forced_shared_vertex:repeatedWithoutCross};
}
function physicalTest(maximum) {
  const values=[];
  for(let x=0;x<=maximum;x++)for(let y=0;y<=maximum;y++)for(let z=0;z<=maximum;z++){
    values.push(directions.reduce((a,d,k)=>
      a+4n**BigInt(6*(d[0]*x+d[1]*y+d[2]*z)+k),0n));
  }
  const seen=new Map();let triples=0,tradePairs=0,repeatedTrades=0,largest=0;
  for(let i=0;i<values.length;i++)for(let j=i;j<values.length;j++)for(let k=j;k<values.length;k++){
    const s=values[i]+values[j]+values[k], old=seen.get(s)||[0,0];
    tradePairs+=old[0]; const repeated=(i===j||j===k);
    repeatedTrades+=repeated ? old[0] : old[1];
    seen.set(s,[old[0]+1,old[1]+ +repeated]);
    largest=Math.max(largest,old[0]+1);triples++;
  }
  return {maximum,vertices:values.length,unordered_triples:triples,distinct_sum_values:seen.size,
          colliding_pairs:tradePairs,collisions_with_a_repeated_vertex:repeatedTrades,largest_fiber:largest};
}
function verify() {
  const g=geometry(),checks=[physicalTest(2),physicalTest(3),physicalTest(4)];
  if (g.forced_shared_vertex!==7732 ||
      JSON.stringify(g.disjoint_by_dimension)!=='{"5":44}' ||
      g.repeated_vertex_specializations_without_forced_shared_vertex.length ||
      checks.some(c=>c.collisions_with_a_repeated_vertex)) throw Error("classification failed");
  return {geometry:g,independent_base_four_checks:checks};
}
if (typeof require!=="undefined" && require.main===module) console.log(JSON.stringify(verify(),null,2));
