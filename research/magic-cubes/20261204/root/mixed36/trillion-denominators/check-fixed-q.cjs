"use strict";
const {optimize,enumerateCores}=require("./check-split-classes.cjs");

function unitDenominatorFilter(p){
  function fix(a){return (a%p+p)%p}
  const cube=Array.from({length:p},()=>[]),classes=new Map();
  for(let i=0;i<p;i++)cube[i*i*i%p].push(i);
  // The scalar group Fp^x acts through its quotient by scalar cubes.
  const cubes=new Set();
  for(let i=1;i<p;i++)cubes.add(i*i*i%p);
  const classBy=new Int32Array(p);
  for(let i=1;i<p;i++)if(!classBy[i]){
    const vec=[];
    for(const v of cubes){const a=i*v%p;classBy[a]=i;vec.push(a)}
    classes.set(i,vec);
  }
  const knownOffsets=[[[9,-2],[33,-2],[33,-9]],[[16,-15],[34,-15],[34,-16]],[[1,-1],[1,-1],[1,-1]]];
  const tables=knownOffsets.map(offsets=>offsets.map(([A,B])=>{
    const yes=new Uint8Array(p*p);
    for(let a=0;a<p;a++)for(let b=0;b<p;b++){
      const c=fix(a**3+b**3-3*a*b*b),d=fix(3*a*a*b-3*a*b*b);
      const u=fix(A*c-B*d),v=fix(A*d+B*c-B*d);
      yes[u*p+v]=1;
    }
    return yes;
  }));
  const allowed=tables.map(()=>new Uint8Array(p));
  const witnesses=tables.map(()=>[]);
  for(const [Q,residues] of classes){
    const done=tables.map(()=>false);
    for(let X=0;X<p;X++)for(const Y of cube[(X**3+721)%p])for(const Z of cube[(X**3+35929)%p]){
      const indices=[[X,Y],[X,Z],[Y,Z]].map(([U,V])=>fix(Q*V)*p+fix(-Q*U));
      for(let i=0;i<3;i++)if(!done[i]&&indices.every((idx,k)=>tables[i][k][idx])){
        done[i]=true;for(const a of residues)allowed[i][a]=1;
        witnesses[i].push([Q,X,Y,Z]);
      }
    }
  }
  // The reduction imposes no new restriction here on q divisible by p.
  for(const row of allowed)row[0]=1;
  return {p,allowed,witnesses};
}
function checkFixed(lists){
  const schedules=[[],[19,37,73,109,127,379],[5,7,11]];
  return lists.map((entry,cover)=>{
    let qs=entry.q.filter(q=>cover===2?q%18===0:(q%9===1||q%9===8));
    const rows=[{condition:"3-adic refinement",remaining:qs.length}];
    for(const p of schedules[cover]){
      const {allowed,witnesses}=unitDenominatorFilter(p);
      qs=qs.filter(q=>allowed[cover][q%p]);
      rows.push({prime:p,admitted_unit_classes:witnesses[cover],remaining:qs.length});
    }
    return {cover,rows,survivors:qs};
  });
}

const candidates=enumerateCores(1000000000000,optimize(1000000).first);
console.log(JSON.stringify(checkFixed(candidates.lists),null,2));
