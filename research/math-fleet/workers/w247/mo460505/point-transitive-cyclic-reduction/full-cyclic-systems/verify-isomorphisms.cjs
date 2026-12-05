#!/usr/bin/env node
"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const systems=JSON.parse(fs.readFileSync(path.join(__dirname,"systems.json"),"utf8"));
const n=133;
const minus=(a,b)=>a>=b?a-b:a+n-b;
function operation(lines) {
  const f=new Uint8Array(n);
  for(const L of lines)for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)
    f[minus(L[j],L[i])]=minus(L[3-i-j],L[i]);
  return Array.from({length:n},(_,a)=>Uint8Array.from({length:n},(_,b)=>(a+f[minus(b,a)])%n));
}
function generationPlan(T) {
  for(let b=2;b<n;b++)for(let a=1;a<b;a++) {
    const list=[0,a,b],index=new Int16Array(n).fill(-1);
    list.forEach((x,i)=>index[x]=i);
    for(let i=1;i<list.length;i++)for(let j=0;j<i;j++) {
      const v=T[list[i]][list[j]];
      if(index[v]<0){index[v]=list.length;list.push(v)}
    }
    if(list.length===n)return {seed:list.slice(0,3),
      products:list.map((x,i)=>Uint8Array.from(list.slice(0,i),y=>index[T[x][y]]))};
  }
  throw Error("no three-point generating set");
}
function pointedIsomorphisms(plan,T) {
  // Every possible image of the two nonzero generators is considered.
  const found=[],image=new Uint8Array(n),seen=new Uint16Array(n);
  let stamp=0;
  for(let u=1;u<n;u++)for(let v=1;v<n;v++) {
    if(u===v)continue;
    stamp++;
    image[0]=0;image[1]=u;image[2]=v;
    seen[0]=seen[u]=seen[v]=stamp;
    let assigned=3,valid=true;
    for(let i=1;valid&&i<assigned;i++)for(let j=0;j<i;j++) {
      const src=plan.products[i][j],dst=T[image[i]][image[j]];
      if(src<assigned) {
        if(image[src]!==dst){valid=false;break}
      } else {
        assert.equal(src,assigned);
        if(seen[dst]===stamp){valid=false;break}
        seen[dst]=stamp;
        image[assigned++]=dst;
      }
    }
    if(valid) {assert.equal(assigned,n);found.push([u,v])}
  }
  return found;
}
const tables=systems.flatMap(model=>model.extensions.map(E=>operation(model.commonGenerators.concat(E))));
const upper=[],multipliers=[];
for(const [i,T] of tables.entries()) {
  const plan=generationPlan(T),row=[];
  for(let j=0;j<tables.length;j++)row.push(j<i?null:pointedIsomorphisms(plan,tables[j]).length);
  upper.push(row);
  const f=T[0],scalars=[];
  for(let u=1;u<n;u++)if(u%7 && u%19 && f.every((v,d)=>f[u*d%n]===u*v%n))scalars.push(u);
  assert.equal(row[i],scalars.length);
  assert.ok(row.every((x,j)=>j===i||x===null||x===0));
  multipliers.push(scalars);
}
const result={pointedIsomorphismsUpperTriangle:upper,allPointStabilizersAsMultipliers:multipliers,
              automorphismGroupOrders:multipliers.map(g=>133*g.length)};
console.log(JSON.stringify(result,null,2));
