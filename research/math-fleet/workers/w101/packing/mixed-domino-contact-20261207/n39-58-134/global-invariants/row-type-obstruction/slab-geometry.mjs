export function slabGeometry(side, tiles) {
  const owner = Array.from({length:side}, () => Array(side).fill(-1));
  for (const [i,[,x,y,w,h]] of tiles.entries()) {
    if (!(w>0 && h>0 && x>=0 && y>=0 && x+w<=side && y+h<=side)) throw Error('bounds');
    for(let v=y;v<y+h;v++) for(let u=x;u<x+w;u++) {
      if(owner[v][u]!==-1) throw Error('overlap');
      owner[v][u]=i;
    }
  }
  if(owner.some(r=>r.includes(-1))) throw Error('hole');
  function axis(a) {
    const rows=a.map(r=>r.reduce((m,i)=>m|1n<<BigInt(i),0n));
    const changes=rows.filter((m,i)=>i===0||m!==rows[i-1]);
    let earlier=0n, splits=0, maxSegments=0;
    for(const m of changes) {
      if((m & ~earlier)===0n) throw Error('missing fresh tile at a cut');
      earlier|=m;
    }
    for(let y=1;y<side;y++) {
      let present=false, any=false;
      for(let x=0;x<side;x++) {
        const internal=a[y][x]!==a[y-1][x];
        if(internal&&!present) maxSegments++;
        if(internal) any=true;
        present=internal;
      }
      if(any) splits++;
    }
    if(splits+1!==changes.length) throw Error('pattern count mismatch');
    return {slabs:splits+1,segments:maxSegments,aligned:maxSegments-splits};
  }
  const horizontal=axis(owner), vertical=axis(owner[0].map((_,x)=>owner.map(r=>r[x])));
  let crosses=0;
  for(let y=1;y<side;y++) for(let x=1;x<side;x++) {
    if(new Set([owner[y-1][x-1],owner[y-1][x],owner[y][x-1],owner[y][x]]).size===4) crosses++;
  }
  const aligned=horizontal.aligned+vertical.aligned;
  if(horizontal.slabs+vertical.slabs!==tiles.length+1-crosses-aligned) throw Error('Euler count');
  return {n:tiles.length,horizontal,vertical,crosses,aligned};
}

export function enumerateSmall(side) {
  const cells=Array(side*side).fill(false), tiles=[];
  let count=0, withCross=0, withAlignment=0, withBoth=0;
  function visit() {
    const empty=cells.indexOf(false);
    if(empty<0) {
      const r=slabGeometry(side,tiles);
      count++; if(r.crosses)withCross++; if(r.aligned)withAlignment++; if(r.crosses&&r.aligned)withBoth++;
      return;
    }
    const x=empty%side, y=Math.floor(empty/side);
    for(let h=1;h<=side-y;h++)for(let w=1;w<=side-x;w++) {
      const indices=[];
      for(let yy=y;yy<y+h;yy++) for(let xx=x;xx<x+w;xx++)indices.push(yy*side+xx);
      if(indices.some(i=>cells[i])) continue;
      for(const i of indices)cells[i]=true;
      tiles.push([tiles.length,x,y,w,h]);visit();tiles.pop();
      for(const i of indices)cells[i]=false;
    }
  }
  visit();return {side,count,withCross,withAlignment,withBoth};
}

if(import.meta.url===`file://${process.argv[1]}`){
  const fs=await import('node:fs');
  const assert=await import('node:assert/strict');
  const read=p=>JSON.parse(fs.readFileSync(new URL(p,import.meta.url)));
  const positives=read('../released-tiles/seed-and-controls.json').positive.map(p=>({mask:p.mask,...slabGeometry(58,p.tiles)}));
  const small=[1,2,3,4].map(enumerateSmall);
  assert.deepEqual({positives,small},read('./slab-geometry-controls.json'));
  console.log(JSON.stringify({positives,small}));
}
