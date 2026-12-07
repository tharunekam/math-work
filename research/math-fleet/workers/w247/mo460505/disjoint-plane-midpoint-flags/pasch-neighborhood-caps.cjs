'use strict';
const assert=require('node:assert/strict');
const {models,range,choose}=require('./pasch-cone-fillings.cjs');
function graphAt(m,a){
  const rays=m.lines.filter(l=>l.includes(a)),signed=range(6).map(()=>Array(6).fill(0));
  for(const [i,j] of choose(range(6),2)){
    const ps=m.pasches.filter(f=>f.includes(rays[i])&&f.includes(rays[j]));
    assert.ok(ps.length<=1);
    const [z,b]=rays[i].filter(x=>x!==a),target=rays[j].filter(x=>x!==a);
    const match=target.filter(p=>m.op[m.op[a][p]][m.op[b][p]]===z);
    assert.equal(match.length,ps.length);
    if(match.length)signed[i][j]=signed[j][i]=match[0]===target[0]?1:-1;
  }
  return {rays:rays.map(l=>l.filter(v=>v!==a)),signed};
}
function local(m){
  const types={},capPolynomials={};
  for(const a of range(13)){
    const {rays,signed}=graphAt(m,a);
    const degrees=signed.map(l=>l.filter(v=>v!==0).length).sort((x,y)=>x-y);
    const triangles=choose(range(6),3).map(([i,j,k])=>signed[i][j]*signed[j][k]*signed[k][i]);
    assert.ok(triangles.every(x=>x>=0));
    const label=degrees.join('')+'/'+triangles.filter(Boolean).length;
    types[label]=(types[label]||0)+1;
    const count=Array(7).fill(0);
    for(let mask=0;mask<729;mask++){
      const A=[],B=[];
      for(let i=0;i<6;i++){
        const bit=Math.floor(mask/3**i)%3;
        if(bit){A.push(rays[i][bit-1]);B.push(rays[i][2-bit]);}
      }
      if([A,B].every(s=>m.lines.every(l=>!l.every(x=>s.includes(x)))))count[A.length]++;
    }
    capPolynomials[count.join(',')]=(capPolynomials[count.join(',')]||0)+1;
    assert.equal(count[5]+count[6],0);
  }
  return {signedPaschGraphTypes:types,pairedCapCountsBySize:capPolynomials};
}
const profiles=models.map(local);
const restrictions=[];
for(let t=0;t<=13;t++){
  const d=13+2*t;
  const excess=d*(d-1)-6*t-24*d;
  const minimum=Math.max(0,Math.ceil(excess/4));
  assert.ok(minimum>=3*(d-25)/2);
  restrictions.push([d,minimum]);
}
assert.equal(restrictions[7][1],3);
const d=39,k=3,outside=130;
assert.equal(d*(d-1)-13*k*(k-1),36*d);
assert.equal(12*d/4,117);
console.log(JSON.stringify({profiles,allCyclicDegreeAndFourNeighborFloors:restrictions,
  allCyclicForcedFourNeighborFlagsAtEachCenter:99,
  extremalRootDesign:{arcSize:40,complementSize:26,fourPointBlocks:117+13,disjointBlocks:outside-117}},null,2));
