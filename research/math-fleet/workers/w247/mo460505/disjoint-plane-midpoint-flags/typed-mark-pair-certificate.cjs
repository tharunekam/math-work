'use strict';
const {models,choose,range}=require('./pasch-cone-fillings.cjs');
const {sourceFactors}=require('./coupled-pasch-marks.cjs');
const assert=require('node:assert/strict');
const model=models[0],local=sourceFactors(model), index=(a,b,n)=> {
  if(a>b)[a,b]=[b,a];return a*n-a*(a-1)/2+b-a;
};
const project=[0,1,2,1,2], points=[],faces=[];
for(let a=0;a<25;a++)for(let b=a;b<25;b++)for(let c=b;c<25;c++) {
  const pairs=[a,b,c], hi=pairs.map(i=>Math.floor(i/5)),lo=pairs.map(i=>i%5);
  const single=Array(10).fill(0),joint=Array(15).fill(0),pasch=Array(15).fill(0);
  for(const i of hi)single[i]++;
  for(const i of lo)single[5+i]++;
  const arr=[...hi,...lo];
  for(const [i,j] of choose(arr,2))joint[index(i,j,5)]++;
  for(const [i,j] of choose(hi,2))pasch[index(project[i],project[j],3)]++;
  hi.forEach((h,i)=>pasch[6+3*project[h]+project[lo[i]]]++);
  points.push({key:pairs,v:[...single,...joint,...pasch]});
}
const f=local.tables[0];
for(let w=0;w<256;w++)if(f.values[w]>=0){
  const marks=f.ids.map((id,v)=>model.lines[id][((w>>(2*v))&3)-1]),p=Array(15).fill(0);
  for(const [i,j] of choose(range(4),2)) {
    const common=model.lines[f.ids[i]].find(t=>model.lines[f.ids[j]].includes(t));
    const stat=k=>marks[k]===undefined?2:marks[k]===common?0:1;
    if(local.degree[f.ids[i]]===3&&local.degree[f.ids[j]]===3)p[index(stat(i),stat(j),3)]++;
    else{const h=local.degree[f.ids[i]]===3?i:j;p[6+3*stat(h)+stat(i+j-h)]++;}
  }
  faces.push({key:w,D:f.values[w],v:p});
}

// Verify the composition of the old Pasch pairs through a point.
for(const p of range(13)) {
  const all=range(26).filter(i=>model.lines[i].includes(p));
  const seen=new Map(), matched=new Set();
  for(const i of all)for(const j of all)if(i<j) {
    const n=local.tables.filter(f=>f.ids.includes(i)&&f.ids.includes(j)).length;
    assert.ok(n<=1);
    if(local.degree[i]===3 && local.degree[j]===3)assert.equal(n,1);
    if(local.degree[i]===1 && local.degree[j]===1)assert.equal(n,0);
    if(local.degree[i]!==local.degree[j]&&n) {
      assert.ok(!matched.has(i)&&!matched.has(j));matched.add(i);matched.add(j);
    }
  }
  assert.equal(matched.size,6);
}
const low=[3,0,9,6,12], high=[9,6,3,12,0];
for(const [id,l] of model.lines.entries()) {
  const counts=[0,0,0,0,0];
  for(const z of range(13).filter(p=>!l.includes(p))) {
    const fixed=l.find(p=>{const [u,v]=l.filter(x=>x!==p);return model.op[model.op[z][u]][model.op[z][v]]===p;});
    for(const p of l) {
      const x=range(26).find(i=>model.lines[i].includes(z)&&model.lines[i].includes(p)), hi=local.degree[x]===3;
      const state=fixed===p?0:fixed===undefined?(hi?4:2):(hi?3:1);
      assert.ok(!(hi&&state===0));counts[state]++;
    }
  }
  assert.deepEqual(counts,local.degree[id]===3?high:low);
}
const Y=[-750,-440,0,0,0,0,995,0,-610,0,-610,1025,494,100,224,0,0,136,0,136,-199,-6,50,-215,136,-149,-414,-720,0,-280,-60,0,0,-1540,270,-380,-890,240,0,-950,550,280];
const dot=(v,w)=>v.reduce((sum,x,i)=>sum+x*w[i],0);
const zero=Array(25).fill(0);
const pointScores=points.map(p=>dot(Y,[1,0,...p.v]));
const faceScores=faces.map(f=>dot(Y,[0,1,...zero,...f.v.map(s=>-s)]));
assert.ok(pointScores.every(s=>s<=0));
assert.ok(faceScores.every((s,i)=>s<=1460*faces[i].D));
function target1560(q) {
  const same2=2*q-13, opposite2=169-2*q;
  const single=[...high.map((v,i)=>same2*v+opposite2*low[i]),...low.map((v,i)=>same2*v+opposite2*high[i])];
  const groupLow=[2,1,2,0,0], groupHigh=[0,0,0,3,2], pair=[];
  for(let i=0;i<5;i++)for(let j=i;j<5;j++) {
    function cross(t) {
      const numbers=groupLow.map((a,k)=>(13-t)*a+t*groupHigh[k]);
      const count=arr=>i===j?arr[i]*(arr[i]-1)/2:arr[i]*arr[j];
      return count(numbers)-(13-t)*count(groupLow)-t*count(groupHigh);
    }
    const C=cross(0),A2=cross(2)-2*cross(1)+C,B2=2*(cross(1)-C)-A2;
    pair.push(12*C+39*B2+6*A2*q);
  }
  return [1560,1560,...single,...pair,...Array(15).fill(0)];
}
for(const q of [0,1])assert.equal(dot(Y,target1560(q)),1560*(22*q-1567));
assert.ok(local.tables.every(f=>f.ids.filter(i=>local.degree[i]===3).length===3));
console.log(JSON.stringify({pointProfiles:points.length,legalPaschProfiles:faces.length,
  maximumPointScore:Math.max(...pointScores),maximumSingleSigningScore:Math.max(...faceScores.filter((_,i)=>!faces[i].D)),
  maximumDoubleSigningScore:Math.max(...faceScores.filter((_,i)=>faces[i].D)),
  meanSquareCutoffWithoutDoubleSignings:[1567,22],varianceCutoffWithoutDoubleSignings:[1275,44]},null,2));
