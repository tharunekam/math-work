"use strict";
// Exact small planted tests. All site and tag arithmetic is BigInt.
function triples(records) {
  const v=[];
  for(let i=0;i<records.length;i++)for(let j=i;j<records.length;j++)for(let k=j;k<records.length;k++){
    const rows=[records[i],records[j],records[k]];
    v.push({sum:rows.reduce((n,r)=>n+r.x,0n),colors:rows.map(r=>r.c)});
  }
  return v;
}
function distinct(records) {
  const a=triples(records);
  return new Set(a.map(t=>t.sum)).size===a.length;
}
function residual(a,b){
  const r=b.slice(),l=[];
  for(const x of a){const j=r.indexOf(x);if(j<0)l.push(x);else r.splice(j,1);}
  return [l,r];
}
function supports(U,V,color){
  const a=U.map(i=>color[i]).sort((x,y)=>x-y);
  const b=V.map(i=>color[i]).sort((x,y)=>x-y);
  return !a.every((v,i)=>v===b[i]);
}
function allAssignments(n,k,visit,prefix=[]){
  if(prefix.length===n){visit(prefix.slice());return;}
  for(let v=0;v<k;v++){prefix.push(v);allAssignments(n,k,visit,prefix);prefix.pop();}
}
function runCase(name,blocks){
  const n=blocks.length, H=Array.from({length:n},(_,j)=>16n**BigInt(j));
  const step=4n*H[n-1]+1n;
  const original=[],raw=[];
  for(let j=0;j<n;j++)for(const d of blocks[j]){
    if(d<0n||d>H[j])throw new Error('source width exceeded');
    original.push({c:j,x:step*4n**BigInt(j)+d});
    raw.push({c:j,x:10n*H[j]+d});
  }
  if(!distinct(original))throw new Error('parent not B3');
  const buckets=new Map(),constraints=[];
  for(const t of triples(raw)){
    const bucket=buckets.get(t.sum)||[];
    for(const other of bucket){
      const all=t.colors.concat(other.colors),last=Math.max(...all);
      const ca=t.colors.filter(c=>c===last).length, cb=other.colors.filter(c=>c===last).length;
      if(ca!==cb)throw new Error('highest rank failed');
      const [u,v]=residual(t.colors,other.colors);
      if(u.length!==v.length||!u.length||u.length>2)throw new Error('incorrect residual');
      constraints.push([u,v]);
    }
    bucket.push(t);
    buckets.set(t.sum,bucket);
  }
  const sidon=[0n,1n,3n,7n,12n];
  const pair=new Set();
  for(let i=0;i<sidon.length;i++)for(let j=i;j<sidon.length;j++){
    const s=sidon[i]+sidon[j];if(pair.has(s))throw new Error('bad tags');pair.add(s);
  }
  if(distinct(sidon.map(x=>({x,c:0}))))throw new Error('test requires non-B3 tags');
  let tests=0,minColors=Infinity;
  for(let k=1;k<=Math.min(n,4);k++)allAssignments(n,k,color=>{
    const good=constraints.every(([u,v])=>supports(u,v,color));
    const M=3n*sidon[k-1]+1n;
    const output=raw.map(r=>({x:M*r.x+sidon[color[r.c]],c:r.c}));
    if(good!==distinct(output))throw new Error('colour test and actual B3 disagree');
    if(good)minColors=Math.min(k,minColors);tests++;
  });
  return {name,sites:raw.length,rawCollisions:constraints.length,singleResiduals:constraints.filter(c=>c[0].length===1).length,
    pairResiduals:constraints.filter(c=>c[0].length===2).length,assignmentChecks:tests,minimumColors:minColors};
}
function run(){
  return [
    runCase('single index exchange',[[0n],[0n],[0n,150n]]),
    runCase('repeated lower pair',[[0n],[0n],[0n],[0n,300n]]),
    runCase('four distinct lower indices',[[0n],[0n],[0n],[0n],[0n,38250n]]),
    runCase('no collision',[[0n],[0n],[0n],[0n,53n]]),
  ];
}
console.log(JSON.stringify(run(),null,2));
