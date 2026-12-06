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

function guarded(a,b,extraBit) {
  const nx=2*a, ny=2*b, old=nx+ny, n=old+(extraBit?1:0), size=2**n;
  const all=(1<<n)-1,xMask=(1<<nx)-1,yMask=((1<<ny)-1)<<nx;
  const fields=[new Uint32Array(size),new Uint32Array(size),new Uint32Array(size)];
  let parentSquares=0,childSquares=0,missing=0,physical=0;
  const hist=[0,0,0,0,0], childH=[[0,0,0,0,0],[0,0,0,0,0]];
  const rows=Array.from({length:3},()=>Array(n).fill(0));
  for(let v=0;v<size;v++){
    const yp=pop(v&yMask)&1;
    let count=0,linear=0;
    for(let h=0;h<a;h++){count+=pop((v>>(2*h))&3)&1;linear^=(v>>(2*h+1))&1;}
    const phi=((count*(count-1)/2)&1)^linear;
    let star=0;
    for(let i=0;i<6;i++){const next=(1+(i>>1))%3;
      if(yp^(pop((v>>(2*next))&3)&1)^(i&1))star|=1<<i;}
    for(let i=6;i<nx;i++)if((count&1)^(pop((v>>(2*(i>>1)))&3)&1)^(i&1))star|=1<<i;
    for(let j=nx;j<old;j++)if(phi^yp^((v>>j)&1))star|=1<<j;
    if(extraBit && (pop(v&((1<<old)-1))&1))star|=1<<old;
    fields[0][v]=star;
  }
  for(let v=0;v<size;v++){
    const s=fields[0][v],tr=fields[0][v^yMask],p=pop(v)&1?(all^v):v;
    assert(((s^tr)&yMask)===yMask);
    fields[1][v]=(s&~yMask)|(p&yMask);
    fields[2][v]=(tr&~yMask)|((p^all)&yMask);
  }
  for(let v=0;v<size;v++)for(let i=0;i<n;i++){
    const u=1<<i;if(v&u)continue;
    physical++;
    for(let c=0;c<3;c++){
      const field=fields[c];assert((field[v]&u)===(field[v^u]&u));
      if(field[v]&u)rows[c][i]++;
      for(let j=i+1;j<n;j++){
        const w=1<<j;if(v&w)continue;
        const total=+!!(field[v]&u)+ +!!(field[v]&w)+ +!!(field[v^u]&w)+ +!!(field[v^w]&u);
        if(!c){hist[total]++;parentSquares++;}else {childH[c-1][total]++;childSquares++;}
      }
    }
    assert(+!!(fields[1][v]&u)+ +!!(fields[2][v]&u)===
      +!!(fields[0][v]&u)+ +!!(fields[0][v^yMask]&u));
    if(!(fields[0][v]&u)){
      let common=fields[0][v]&fields[0][v^u], witness=false;
      while(common){const k=common&-common;if(fields[0][v^k]&u){witness=true;break;}common^=k;}
      assert(witness);missing++;
    }
  }
  for(const counts of rows)assert(counts.every(c=>c===size/4));
  assert(hist[4]===0 && hist[0]*16===(nx-6)*ny*size);
  for(const h of childH)assert(h[0]===0 && h[4]===0);
  return {n,originalX:nx,guards:6,Y:ny,extraBit,physicalLoadsChecked:physical,missingEdgesLocked:missing,
    parentSquares,childSquares,retainedInEachDirection:size/4,sourceHistogram:hist,childHistograms:childH};
}

function sixGuard() {
  const star=v=>{let m=0;for(let i=0;i<6;i++){
    const following=(1+(i>>1))%3;
    if((pop((v>>(2*following))&3)&1)^(i&1))m|=1<<i;
  }return m;};
  return [0,63].map(flip=>{
    const g=Array.from({length:64},(_,v)=>star(v)^flip),faces=[0,0,0,0,0];let locked=0;
    for(let x=0;x<64;x++){assert(pop(g[x])===3);
      for(let i=0;i<6;i++){const e=1<<i;if(x&e)continue;
        assert((g[x]&e)===(g[x^e]&e));
        if(!(g[x]&e)){
          let ok=false;for(let j=0;j<6;j++){const h=1<<j;
            if((g[x]&h)&&(g[x^e]&h)&&(g[x^h]&e))ok=true;}
          assert(ok);locked++;
        }
        for(let j=i+1;j<6;j++){const h=1<<j;if(x&h)continue;
          faces[+!!(g[x]&e)+ +!!(g[x]&h)+ +!!(g[x^e]&h)+ +!!(g[x^h]&e)]++;}
      }
    }
    assert(!faces[0] && !faces[4] && locked===96);
    return {complement:!!flip,vertices:64,edges:96,missingEdgesLocked:locked,faces};
  });
}
console.log(JSON.stringify({sixGuard:sixGuard(),instances:[2,3,4].flatMap(t=>[false,true].map(r=>construction(t,r))),guarded:[[4,1,false],[4,1,true],[4,2,false],[4,4,false],[5,3,true]].map(args=>guarded(...args))},null,2));
