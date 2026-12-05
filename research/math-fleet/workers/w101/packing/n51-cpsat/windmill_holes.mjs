// Enumerate a 176-square windmill with four guillotine blocks and one
// arbitrary rectangular hole. Reflection/rotation reduces the possible
// missing blocks to the central block or one selected outer block. Each
// record is a complete geometric layout of the fixed component rectangles.
// On stdout, emit inputs for two_region_packing.cpp. E.g.:
//   node windmill_holes.mjs 55000000 > two-region.in
//   g++ -O3 -std=c++17 two_region_packing.cpp -o two-region
//   ./two-region < two-region.in
// Add --geometry to write the component catalog and the full seed geometry.
//
// Run with `node guillotine.mjs`. This exhausts guillotine dissections for one
// or both square boards. A nonguillotine board can still tile successfully.
function allRectangles(pieces, maximumSide, targetSides) {
  const queue = [];
  const seen = Array.from({length:maximumSide+1}, () => new Set());
  const edges = Array.from({length:maximumSide+1}, () => []);
  const squareRoots = Object.fromEntries(targetSides.map(side => [side, []]));
  let possibleJoins = 0;

  function add(mask, a, b, left, right, common) {
    const width = Math.min(a,b), height = Math.max(a,b);
    // Given the subset and the shorter dimension, area determines the longer.
    if (height > maximumSide || seen[width].has(mask)) return;
    seen[width].add(mask);
    queue.push({mask, width, height, left, right, common});
  }
  for (let i = 0; i < pieces.length; i++) {
    const [label, width, height] = pieces[i];
    add(1n << BigInt(i), width, height, -1, -1, 0);
  }
  for (let i = 0; i < queue.length; i++) {
    const {mask, width, height} = queue[i];
    if (width === height && squareRoots[width]) squareRoots[width].push(i);
    // Each root cut of a guillotine rectangle joins two disjoint subtrees
    // sharing a complete edge. Rigid rotations allow either edge to be used.
    const orientations = width === height ? [[width,height]] : [[width,height],[height,width]];
    for (const [common, extension] of orientations) {
      for (const [previous, otherExtension] of edges[common]) {
        if (extension + otherExtension > maximumSide) continue;
        possibleJoins++;
        const secondMask = queue[previous].mask;
        if ((mask & secondMask) === 0n) {
          add(mask | secondMask, common, extension + otherExtension, i, previous, common);
        }
      }
    }
    for (const [common, extension] of orientations) edges[common].push([i,extension]);
  }

  return queue.map(n=>[n.mask.toString(16),n.width,n.height,n.left,n.right,n.common]);
}

function fourBlocks(raw,W,missing,loB=1,hiB=W,max=1e6) {
 const rows=raw.map(([hex,w,h,l,r,c])=>({m:BigInt('0x'+hex),w,h,l,r,c}));
 const types=new Map(),ww=Array.from({length:W+1},()=>[]),hh=Array.from({length:W+1},()=>[]),key=(w,h)=>w*(W+1)+h;
 function add(i,w,h){if(w>=W||h>=W)return;const m=rows[i].m;let g=types.get(key(w,h));if(!g){g={w,h,must:m,ids:[]};types.set(key(w,h),g);ww[w].push(g);hh[h].push(g);}g.must&=m;g.ids.push(i);}
 for(let i=0;i<rows.length;i++){const z=rows[i];add(i,z.w,z.h);if(z.w!==z.h)add(i,z.h,z.w);}
 let geometry=0,nodes=0,completions=0;const holes=new Map(),selected=new Int32Array(4);
 function pick(groups,i,m,hole){if(i===4){completions++;const [x,y,w,h]=hole,key=m.toString(16)+'_'+Math.min(w,h)+'_'+Math.max(w,h);if(!holes.has(key)){
     holes.set(key,{occupied:m.toString(16),hole:hole,blocks:groups.map(([g,x,y],j)=>[selected[j],x,y,g.w,g.h])});}return;}
   nodes++;for(const j of groups[i][0].ids){const m2=rows[j].m;if(m&m2)continue;selected[i]=j;pick(groups,i+1,m|m2,hole);}}
 for(let b=loB;b<hiB&&holes.size<max;b++)for(const low of ww[b]){const c=low.h;
   for(const right of ww[W-b]){const d=right.h;if(d<=c||d>=W||(low.must&right.must))continue;const two=low.must|right.must;
     for(const left of hh[W-c]){const a=left.w;if(a>=b||(left.must&two))continue;const goal=missing==='center'?types.get(key(W-a,W-d)):types.get(key(b-a,d-c));if(!goal)continue;
       if(goal.must&(two|left.must))continue;geometry++;
       const far=missing==='center'?[goal,a,d]:[goal,a,c],hole=missing==='center'?[a,c,b-a,d-c]:[a,d,W-a,W-d];
       pick([[low,0,0],[right,b,0],[left,0,c],far].sort((x,y)=>x[0].ids.length-y[0].ids.length),0,0n,hole);
     }
   }
 }
 return {missing,range:[loB,hiB],geometry,nodes,completions,distinct:holes.size,holes:[...holes.values()]};
}
const budget=Number(process.argv[2]||55000000);
if(!Number.isSafeInteger(budget)||budget<1)throw Error('node limit must be a positive integer');
const pieces=Array.from({length:51},(_,i)=>[i+1,i+1,i+2]);
const raw=allRectangles(pieces,176,[]);
const seeds=[];
for(const missing of ['outer','center']){
  for(let start=1;start<176;start+=25){
    const group=fourBlocks(raw,176,missing,start,Math.min(176,start+25));
    seeds.push(...group.holes);
  }
}
if(process.argv.includes('--geometry')){
  console.log(JSON.stringify({catalog:raw,geometries:seeds}));
}else{
  const used=new Set();
  for(let i=0;i<seeds.length;i++){
    const seed=seeds[i], mask=BigInt('0x'+seed.occupied), [x,y,w,h]=seed.hole;
    const signature=[seed.occupied,Math.min(w,h),Math.max(w,h)].join('_');
    if(used.has(signature))continue;
    used.add(signature);
    const pool=pieces.map(p=>p[0]).filter(k=>!(mask&(1n<<BigInt(k-1))));
    if(pool.length>30 || w*h%2)continue;
    console.log([i,w,h,126,126,pool.length,budget,...pool].join(' '));
  }
}
