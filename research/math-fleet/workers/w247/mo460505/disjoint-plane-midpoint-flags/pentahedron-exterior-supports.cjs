'use strict';

const indices = [0, 1, 2, 3, 4];
const edges = [], triangles = [], slots = [];
for (const i of indices) for (const j of indices) if (i < j) {
  edges.push([i,j]);
  for (const k of indices) if (j < k) triangles.push([i,j,k]);
}
function edge(i,j) { return edges.findIndex(e => e.includes(i) && e.includes(j)); }
function groupsOf(a, k, f, start=0, taken=[]) {
  if (!k) {f(taken); return;}
  for (let i=start; i<=a.length-k; ++i) groupsOf(a,k-1,f,i+1,[...taken,a[i]]);
}
triangles.forEach((t,n) => {
  for (const center of t) {
    const [j,k]=t.filter(v=>v!==center);
    slots.push({center, t:n, e:[edge(center,j),edge(center,k)],
      omissions:indices.filter(v=>!t.includes(v))});
  }
});
const localChoices=indices.map(i => {
  const v=indices.filter(x=>x!==i);
  return Array.from({length:16},(_,m)=>v.filter((x,j)=>m&(1<<j)));
});
function profiles(n) {
  const out=[];
  for(let one=0;one<=n;++one)for(let two=0;two+one<=n;++two)for(let four=0;four+two+one<=n;++four){
    const three=n-one-two-four, pairs=two+3*three+6*four;
    if(one+2*two+3*three+4*four===60 && pairs<=60 && !(pairs%2) && two>=6*four){
      out.push({one,two,three,four,missing:(60-pairs)/2});
    }
  }
  return out;
}
function supportKey(sets) {
  return sets.map(s=>[...s].sort((a,b)=>a-b).join('.')).sort().join(',');
}
function census(n, localRestriction=true) {
  const rows=[], omi=[], fourStars=[];
  for (const {one,two,three,four} of profiles(n)) {
    function chooseLocal(i, oddSlots, starTriples) {
      if(i<5){
        if(fourStars.length<four && oddSlots+6<=two) {
          fourStars.push(i); omi.push([]); chooseLocal(i+1,oddSlots+6,starTriples); omi.pop(); fourStars.pop();
        }
        for (const s of localChoices[i]) {
          const d=s.length, odd=d*(4-d);
          if(odd+oddSlots>two || starTriples+d>three) continue;
          omi.push(s); chooseLocal(i+1,oddSlots+odd,starTriples+d); omi.pop();
        }
        return;
      }
      if(fourStars.length!==four || (two-oddSlots)%2 || (three-starTriples)%2)return;
      const starContrib=slots.map(p=>(fourStars.includes(p.center)?1:0)+p.omissions.filter(v=>omi[p.center].includes(v)).length);
      const eligible=triangles.map((_,t)=>[3*t,3*t+1,3*t+2].every(j=>!starContrib[j])?t:-1).filter(t=>t>=0);
      groupsOf(eligible,(three-starTriples)/2, selected=>{
        const trianglesChosen=new Set(selected);
        const counts=starContrib.map((v,i)=>v+(trianglesChosen.has(slots[i].t)?2:0));
        const vacant=counts.map((x,i)=>x===0?i:-1).filter(i=>i>=0);
        groupsOf(vacant,(two-oddSlots)/2, doubled=>{
          const paired=new Set(doubled);
          const missing=vacant.filter(k=>!paired.has(k));
          const localOK=indices.every(i=>fourStars.includes(i)||omi[i].length>0||missing.some(k=>slots[k].center===i));
          if(localRestriction&&!localOK)return;
          const sets=[];
          for(const i of fourStars)sets.push(edges.flatMap((e,j)=>e.includes(i)?[j]:[]));
          omi.forEach((subs,i)=>subs.forEach(j=>sets.push(edges.flatMap((e,k)=>e.includes(i)&&!e.includes(j)?[k]:[]))));
          for(const t of selected){
            const [a,b,c]=triangles[t],p=[edge(a,b),edge(a,c),edge(b,c)];
            sets.push(p,p);
          }
          slots.forEach((s,k)=>{if(counts[k]===1)sets.push(s.e);if(paired.has(k))sets.push(s.e,s.e);});
          const degree=new Uint8Array(10);
          sets.forEach(s=>s.forEach(h=>++degree[h]));
          if(degree.some(v=>v>6)||degree.reduce((s,v)=>s+6-v,0)!==one)return;
          for(let h=0;h<10;++h)for(let j=degree[h];j<6;++j)sets.push([h]);
          if(sets.length!==n)throw Error('profile count');
          rows.push({profile:[one,two,three,four], supports:supportKey(sets)});
        });
      });
    }
    chooseLocal(0,0,0);
  }
  return rows;
}
function perms(a) {
  return a.length?a.flatMap((v,i)=>perms(a.filter((_,j)=>j!==i)).map(t=>[v,...t])):[[]];
}
function orbits(rows) {
  const maps=perms(indices).map(p=>edges.map(([a,b])=>edge(p[a],p[b])));
  const seen=new Set(), answer=[];
  for(const row of rows)if(!seen.has(row.supports)){
    const sets=row.supports.split(',').map(s=>s.split('.').map(Number));let size=0;
    for(const p of maps){
      const k=supportKey(sets.map(s=>s.map(i=>p[i])));
      if(!seen.has(k)){seen.add(k);++size;}
    }
    answer.push({...row,size});
  }
  return answer;
}

module.exports={census,orbits,profiles};
