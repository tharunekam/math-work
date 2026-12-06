"use strict";

function assert(test) {
  if (!test) throw Error("paired saturation verification failed");
}

function pop(mask) {
  let count = 0;
  for (; mask; mask &= mask-1) count++;
  return count;
}

function construction(t, reverse) {
  const n = 4*t, dimX = 2*t, vertices = 2**n;
  const axes = (1<<n)-1, xAxes = (1<<dimX)-1, yAxes = axes^xAxes;
  const field = new Uint32Array(vertices);
  for (let v=0;v<vertices;v++) {
    const pair = Array.from({length:t}, (_,h) => pop((v>>(2*h))&3)&1);
    const sum = pair.reduce((a,b)=>a+b,0);
    let q = (sum*(sum-1)/2)&1;
    for (let i=0;i<dimX;i++) {
      q ^= (i&1)&((v>>i)&1);
      const value = (sum&1)^pair[i>>1]^(i&1);
      if (value) field[v] |= 1<<i;
    }
    const y = pop(v & yAxes)&1;
    for (let j=dimX;j<n;j++) if (q ^ y ^ ((v>>j)&1)) field[v] |= 1<<j;
  }
  function detour(g,x,i) {
    const dir = 1<<i;
    let possible = (g[x]&g[x^dir]) & ~dir;
    while (possible) {
      const step = possible & -possible;
      if (g[x^step]&dir) return true;
      possible ^= step;
    }
    return false;
  }
  function stats(g, demandSaturated) {
    const rows = Array(n).fill(0), faces = Array(5).fill(0);
    let xVacancy=0, unfixed=0;
    for (let v=0;v<vertices;v++) for (let i=0;i<n;i++) {
      const a=1<<i;
      if (v&a) continue;
      assert(!!(g[v]&a)===!!(g[v^a]&a));
      if (g[v]&a) rows[i]++;
      else if (demandSaturated && !detour(g,v,i)) unfixed++;
      for (let j=i+1;j<n;j++) {
        const b=1<<j;
        if (v&b) continue;
        const e=+!!(g[v]&a)+ +!!(g[v]&b)+ +!!(g[v^a]&b)+ +!!(g[v^b]&a);
        faces[e]++;
        if (e===0 && j<dimX) xVacancy++;
      }
    }
    assert(!faces[4] && !unfixed && !xVacancy);
    return {rows,faces};
  }
  const original = stats(field,false), completed = field.slice();
  assert(original.rows.every(c=>2*c===vertices/2));
  assert(original.faces[0]===t*t*vertices/4);
  let inserted=0,detouredMissingY=0;
  for(let v=0;v<vertices;v++) for(let j=dimX;j<n;j++) {
    const b=1<<j;
    if (!(v&b) && !(field[v]&b)) {
      assert(detour(field,v,j));detouredMissingY++;
    }
  }
  for(let step=0;step<n;step++) {
    const i=reverse ? n-1-step : step, a=1<<i;
    for(let z=0;z<vertices;z++) {
      const v=reverse ? vertices-1-z : z;
      if((v&a) || (completed[v]&a) || detour(completed,v,i)) continue;
      assert(i<dimX);
      completed[v]|=a; completed[v^a]|=a; inserted++;
    }
  }
  const after=stats(completed,true);
  for(let v=0;v<vertices;v++){
    const extra=completed[v]^field[v];
    assert(!(extra & yAxes) && pop(extra)<=1);
  }
  assert(inserted>0 && 2*inserted<=vertices);
  assert(after.faces[0]>0 && after.faces[0]<=original.faces[0]);
  const first=new Uint32Array(vertices), second=new Uint32Array(vertices);
  let physical=0;
  for(let v=0;v<vertices;v++){
    const translated=completed[v^yAxes];
    assert(((completed[v]^translated)&yAxes)===yAxes);
    const fullParity=pop(v)&1 ? (axes^v) : v;
    first[v]=(completed[v]&xAxes)|(fullParity&yAxes);
    second[v]=(translated&xAxes)|((axes^fullParity)&yAxes);
    for(let i=0;i<n;i++)if(!(v&(1<<i))){
      assert(((first[v]>>i)&1)+((second[v]>>i)&1)===
        ((completed[v]>>i)&1)+((translated>>i)&1));
      physical++;
    }
  }
  const f=stats(first,false),s=stats(second,false);
  assert(!f.faces[0] && !s.faces[0]);
  assert(f.rows.every((a,i)=>a===after.rows[i] && a===s.rows[i]));
  return {n,reverse,edges:after.rows.reduce((a,b)=>a+b,0),inserted,missingYDetours:detouredMissingY,
    sourceEmpty:original.faces[0],saturatedEmpty:after.faces[0],saturatedHistogram:after.faces,
    childEmpty:[f.faces[0],s.faces[0]],physicalCounts:physical, rows:after.rows};
}

console.log(JSON.stringify({instances:[2,3,4].flatMap(t=>[false,true].map(r=>construction(t,r)))},null,2));
