'use strict';
const assert=require('node:assert/strict');
const {halfRows}=require('./enumerate.cjs');
const {layout}=require('./balanced.cjs');

function catalogue(balanced,unbalanced,fixed,connected){
  const mask45=(1n<<45n)-1n,limit=1n<<90n;
  const population=x=>x.toString(2).replace(/0/g,'').length;
  function reflect(w){let y=0n;for(let i=0;i<90;i++){y=(y<<1n)|(w&1n);w>>=1n;}return y;}
  function physical(w){
    const sites=Array.from({length:90},(_,i)=>Boolean(w&(1n<<BigInt(i))));
    for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++)
      if([0,1,2,3].every(j=>sites[a+j*d]))return false;
    return true;
  }
  const cmp=(a,b)=>BigInt(a)<BigInt(b)?-1:BigInt(a)>BigInt(b)?1:0;
  const all=new Set(),axis=[],canonical=[];
  function include(x,j,onlyRepresentative){
    const w=BigInt(x),m=reflect(w);
    assert(w>0n&&w<limit);assert.equal(population(w),40);assert.equal(population(w&mask45),j);
    assert(physical(w));if(onlyRepresentative)assert((w&mask45)<=(m&mask45));
    assert(!all.has(x));all.add(x);
    if(w===m)axis.push(x);else{assert(!all.has(m.toString()));all.add(m.toString());}
  }
  const sorted=balanced.rows.slice().sort((a,b)=>a.even-b.even||a.part-b.part);
  assert.equal(sorted.length,layout.reduce((s,p)=>s+p[1],0));
  for(const [a,pieces] of layout){
    const rows=sorted.filter(r=>r.even===a);
    const sideCount=Math.min(halfRows(23,a).length,halfRows(22,20-a).length);
    assert.equal(rows.length,pieces);
    for(let i=0;i<pieces;i++){
      const row=rows[i];
      assert.equal(row.part,i);assert.equal(row.parts,pieces);
      assert.equal(row.first,Math.floor(i*sideCount/pieces));assert.equal(row.stop,Math.floor((i+1)*sideCount/pieces));
      for(const x of row.boards){
        let e=0,w=BigInt(x);
        for(let i=0;i<45;i+=2)e+=Number((w>>BigInt(i))&1n);
        assert.equal(e,a);include(x,20,true);canonical.push(x);
      }
    }
  }
  const balancedCount=all.size;
  assert.deepEqual(axis.sort(cmp),fixed.boards.slice().sort(cmp));
  for(const x of connected.balanced)assert(all.has(x));
  for(const side of unbalanced)for(const x of side.boards)include(x,side.leftPopulation,false);
  const anchored=new Map(),bySpan={},byLeft={},fixedBySpan={};
  for(const x of all){
    let w=BigInt(x);
    const n=population(w&mask45);byLeft[n]=(byLeft[n]||0)+1;
    while(!(w&1n))w>>=1n;
    const width=w.toString(2).length,key=w.toString();
    bySpan[width]=(bySpan[width]||0)+1;anchored.set(key,width);
    if(reflect(BigInt(x))===BigInt(x))fixedBySpan[width]=(fixedBySpan[width]||0)+1;
  }
  const shapes={},countsByWidth={};
  for(const [x,span] of anchored){
    shapes[span]=(shapes[span]||0)+1;
    for(let i=0;i<=90-span;i++)assert(all.has((BigInt(x)<<BigInt(i)).toString()));
  }
  for(const [span,n] of Object.entries(shapes))assert.equal(bySpan[span],n*(91-Number(span)));
  const first87=[...anchored].filter(p=>p[1]===87).map(p=>p[0]).sort(cmp);
  assert.deepEqual(first87,['129748919153371776719903287','142869426419483925776917867']);
  for(let w=87;w<=90;w++)countsByWidth[w]=Object.entries(shapes).reduce((s,[k,v])=>s+v*Math.max(0,w-Number(k)+1),0);
  assert.equal(countsByWidth[90],all.size);
  const extensions=(words,width)=>{
    const fresh=1n<<BigInt(width),valid=[];
    for(const raw of words){const w=BigInt(raw);let ok=true;
      // The only new physical progression has right endpoint exactly width.
      for(let step=1;3*step<=width;step++){
        if([1,2,3].every(j=>Boolean(w&(1n<<BigInt(width-j*step))))){ok=false;break;}
      }
      if(ok)valid.push((w|fresh).toString());
    }
    return valid.sort(cmp);
  };
  const all91=extensions(all,90),all92=extensions(all91,91);
  assert(all91.includes('2029079511990021470404095213'));
  assert.deepEqual(all92,[]);
  for(const x of all91){
    const w=BigInt(x),sites=Array.from({length:91},(_,i)=>Boolean(w&(1n<<BigInt(i))));
    assert.equal(sites.filter(Boolean).length,41);assert(sites[0]&&sites[90]);
    for(let d=1;3*d<91;d++)for(let a=0;a+3*d<91;a++)
      assert(![0,1,2,3].every(j=>sites[a+j*d]));
    const rev=BigInt('0b'+w.toString(2).padStart(91,'0').split('').reverse().join('')).toString();
    assert(all91.includes(rev));
  }
  const visible93=new Set();
  for(const word of all)for(const offset of [0,3]){
    const base=BigInt(word)<<BigInt(offset),outside=offset===0?[90,91,92]:[0,1,2];
    for(const [a,b] of [[0,1],[0,2],[1,2]]){
      const w=base|(1n<<BigInt(outside[a]))|(1n<<BigInt(outside[b]));
      let free=true;
      for(let d=1n;3n*d<93n;d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d))){free=false;break;}
      if(free)visible93.add(w.toString());
    }
  }
  return {population:40,width:90,parts:sorted.length,
    leftWords:sorted.reduce((s,r)=>s+r.leftWords,0),nearNodes:sorted.reduce((s,r)=>s+r.nearNodes,0),
    residualStates:sorted.reduce((s,r)=>s+r.residualStates,0),physicalBoards:sorted.reduce((s,r)=>s+r.physicalBoards,0),
    balancedCanonical:canonical.length,balancedLabelled:balancedCount,unbalancedLabelled:all.size-balancedCount,
    labelled:all.size,reflectionOrbits:(all.size+axis.length)/2,byLeft,bySpan,shapes,fixedBySpan,countsByWidth,
    fixed:axis,extremizers91:all91,nextPopulation42:all92,visibleExtremizers93:[...visible93].sort(cmp),boards:[...all].sort(cmp)};
}
module.exports={catalogue};
if(require.main===module){
  const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
  const side=read('equality-21.json'),other=read('equality-22-through-24.json');
  const result=catalogue(read('balanced-progress.json'),[side,...other.sides],read('reflection-fixed.json'),read('exchange-balanced.json'));
  assert.deepEqual(result,read('catalogue40.json'));
  const {boards,...summary}=result;console.log(JSON.stringify(summary));
}
