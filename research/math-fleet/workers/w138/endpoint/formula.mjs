function endpointFormula(omitted, depth, onlyNoOldFive=false){
  const vertices=Array.from({length:15},(_,n)=>n+1);
  function tuples(v,k){
    if(k===0) return [[]];
    return v.flatMap((x,i)=>tuples(v.slice(i+1),k-1).map(t=>[x,...t]));
  }
  const pairs=tuples(vertices,2), triples=tuples(vertices,3);
  const ids=new Map; let n=0; const rows=[];
  const variable=(...name)=>{const key=String(name);if(!ids.has(key)) ids.set(key,++n);return ids.get(key)};
  const col=(...t)=>variable('g',...t), A=(k,...p)=>variable('a',k,...p);
  for(const t of triples) col(...t);
  for(let tag=1;tag<=4;tag++) for(const p of pairs) A(tag,...p);
  for(const quad of tuples(vertices,4)) {
    const packet=tuples(quad,3).map(t=>col(...t));
    for(const [x,y,z] of tuples(packet,3)) rows.push([x,-y,z],[-x,y,-z]);
  }
  for(const s of tuples(vertices,5)) rows.push([0,1,2].map(i=>-col(...s.slice(i,i+3))));
  for(const s of tuples(vertices,6)) rows.push([0,1,2,3].map(i=>col(...s.slice(i,i+3))));
  for(const [a,b] of pairs) {
    const inside=vertices.filter(x=>a<x&&x<b);
    rows.push([-A(3,a,b),-A(2,a,b)],[-A(1,a,b),-A(4,a,b)]);
    for(const x of inside) rows.push([-col(a,x,b),A(1,a,b)]);
    for(const [x,y] of tuples(inside,2)) rows.push([-col(a,x,y),-col(x,y,b),A(3,a,b)],[col(a,x,y),col(x,y,b),A(2,a,b)]);
    for(const [x,y,z] of tuples(inside,3)) rows.push([col(a,x,y),col(x,y,z),col(y,z,b),A(4,a,b)]);
  }
  for(const [a,b,c,v] of [[6,7,8,1],[7,8,9,0],[6,7,9,0],[6,8,9,0],[4,5,6,0],[7,10,11,0],[5,7,9,0]])
    rows.push([(omitted===0?col(a,b,c):col(15-c,15-b,15-a))*(v?1:-1)]);
  if(onlyNoOldFive) {
    for(const s of tuples(vertices,5)) rows.push([0,1,2].map(i=>col(...s.slice(i,i+3))));
    return {n,rows};
  }
  const M=(d,...p)=>variable('mark',d,...p), B=(...p)=>variable('end',...p);
  for(const s of tuples(vertices,5)) rows.push([...([0,1,2].map(i=>col(...s.slice(i,i+3)))),M(0,s[0],s[1])]);
  for(const s of tuples(vertices,4)) rows.push([-col(...s.slice(0,3)),-col(...s.slice(1,4)),B(s[0],s[1])]);
  for(let d=0;d<depth;d++) {
    for(const p of pairs) rows.push([-M(d,...p),M(d+1,...p)]);
    for(const [a,b,c] of triples) {
      const v=col(a,b,c);
      for(const [p,q] of [[ [a,b],[a,c] ],[ [a,c],[b,c] ]])
        rows.push([-M(d,...p),-v,M(d+1,...q)],[-M(d,...q),v,M(d+1,...p)]);
    }
    for(const h of vertices) {
      const t4=variable('true4',d,h), t3=variable('true3',d,h), inside=vertices.filter(x=>x<h);
      for(const x of inside) rows.push([-M(d,x,h),t3]);
      for(const [x,y] of tuples(inside,2))
        rows.push([-M(d,x,y),-col(x,y,h),t4],[-t4,col(x,y,h),M(d+1,x,y)]);
      for(const [u,v,w] of tuples(inside,3))
        rows.push([-t3,col(u,v,w),col(v,w,h),M(d+1,u,v)]);
    }
  }
  for(const p of pairs) rows.push([-M(depth,...p),-B(...p)]);
  return {n,rows};
}
import {writeFileSync} from "node:fs";
const [omitted,depth,kind,out] = process.argv.slice(2);
const result=endpointFormula(Number(omitted),Number(depth),kind==="no-old-five");
writeFileSync(out,"p cnf "+result.n+" "+result.rows.length+"\n"+result.rows.map(row=>row.join(" ")+" 0\n").join(""));
