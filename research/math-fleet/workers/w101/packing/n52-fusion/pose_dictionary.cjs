"use strict";

// Search a finite dictionary of integer positions for a square tiling.
// The caller supplies every admitted pose. No rounding occurs during search.
function solveDictionary(side, labels, poses, limit = Infinity, useSymmetry = false) {
  if (!Number.isSafeInteger(side) || side < 1 || side > 65535 || labels.some(k=>!Number.isSafeInteger(k)||k<1) || new Set(labels).size !== labels.length)
    throw Error("invalid dimensions or repeated label");
  if (labels.reduce((s,k)=>s+k*(k+1),0) !== side*side) throw Error("inventory area mismatch");
  const index = new Map(labels.map((k,i)=>[k,i])), starts = new Map(), ends = new Map();
  const unique = new Set(), count = new Uint32Array(labels.length);
  function insertion(table,key,p) {
    if (!table.has(key)) table.set(key,[]);
    table.get(key).push(p);
  }
  for (const pose of poses) {
    const {k,x,y,width:w,height:h}=pose, id=index.get(k);
    if (id===undefined || ![x,y,w,h].every(Number.isSafeInteger) ||
        x<0 || y<0 || x+w>side || y+h>side || Math.min(w,h)!==k || Math.max(w,h)!==k+1)
      throw Error("invalid rectangle pose");
    const key=[id,x,y,w].join(",");
    if (unique.has(key)) continue;
    unique.add(key); count[id]++;
    const p={k,x,y,width:w,height:h,id};
    insertion(starts,y*(side+1)+x,p);
    insertion(ends,y*(side+1)+x+w,p);
  }
  if (useSymmetry) for(const list of starts.values())for(const p of list) {
    // A diagonal reflection and horizontal reflection generate all eight isometries.
    for(const [x,y,w] of [[p.y,p.x,p.height],[side-p.width-p.x,p.y,p.width]])
      if(!unique.has([p.id,x,y,w].join(","))) throw Error("dictionary is not dihedrally closed");
  }
  const bits = labels.map((_,i)=>labels.length<=32?(1<<i):0);
  let cornerLabel=0;
  const allowed=(p)=>!used[p.id] && (!useSymmetry || (
    (p.x!==0 || p.y!==0 || p.width<=p.height) &&
    (p.k>=cornerLabel || !((p.x===0 || p.x+p.width===side) && (p.y===0 || p.y+p.height===side)))));
  const heights = new Uint16Array(side), used = new Uint8Array(labels.length), stack=[];
  const stats={nodes:0,deadRuns:0,reusedMust:0,conflictingValleys:0,forced:0,maxDepth:0,poses:unique.size},empty=[];
  let exhausted=true, witness=null;
  function visit() {
    if (stats.nodes>=limit) {exhausted=false;return;}
    stats.nodes++;stats.maxDepth=Math.max(stats.maxDepth,stack.length);
    if (stack.length===labels.length) {
      if (!heights.every(y=>y===side)) throw Error("area or skyline mismatch");
      witness=stack.map(({id,...p})=>p);return;
    }
    let best,allRequired=0;
    const choices=[];
    for(let a=0;a<side;) {
      const h=heights[a];let b=a+1;
      while(b<side && heights[b]===h)b++;
      if (h<side && (a===0 || heights[a-1]>h) && (b===side || heights[b]>h)) {
        // Every tile touching row h in this valley starts at height h.
        // A path between the two vertical walls remains necessary even after
        // allowing label reuse. Both endpoints then supply exact branch sets.
        const left=new Uint8Array(b-a+1),right=new Uint8Array(b-a+1),row=h*(side+1);
        const mustLeft=new Int32Array(b-a+1),mustRight=new Int32Array(b-a+1);
        left[0]=1; right[b-a]=1;
        for (let x=a;x<b;x++) if(left[x-a]) {
          for (const p of starts.get(row+x)||empty)
            if (allowed(p) && x+p.width<=b) {
              const u=x-a,v=u+p.width,bit=bits[p.id];
              if(mustLeft[u]&bit){stats.reusedMust++;continue;}
              const required=mustLeft[u]|bit;
              mustLeft[v]=left[v]?(mustLeft[v]&required):required;left[v]=1;
            }
        }
        if (!left[b-a]) {stats.deadRuns++;return;}
        for (let x=b;x>a;x--) if(right[x-a]) {
          for (const p of ends.get(row+x)||empty)
            if (allowed(p) && x-p.width>=a) {
              const u=x-a,v=u-p.width,bit=bits[p.id];
              if(mustRight[u]&bit)continue;
              const required=mustRight[u]|bit;
              mustRight[v]=right[v]?(mustRight[v]&required):required;right[v]=1;
            }
        }
        if(!right[0]){stats.deadRuns++;return;}
        const required=mustLeft[b-a]|mustRight[0];
        if(required & allRequired){stats.conflictingValleys++;return;}
        allRequired|=required;
        const l=(starts.get(row+a)||empty).filter(p=>allowed(p)&&p.width<=b-a&&right[p.width]&&!(mustRight[p.width]&bits[p.id]));
        const r=(ends.get(row+b)||empty).filter(p=>allowed(p)&&p.width<=b-a&&left[b-a-p.width]&&!(mustLeft[b-a-p.width]&bits[p.id]));
        choices.push([l,required],[r,required]);
      }
      a=b;
    }
    for(const [opts,here] of choices){
      const other=allRequired & ~here;
      const valid=other?opts.filter(p=>!(bits[p.id]&other)):opts;
      if(!best||valid.length<best.length)best=valid;
    }
    if (!best || !best.length) {stats.deadRuns++;return;}
    if (best.length===1) stats.forced++;
    for (const p of best) {
      if (useSymmetry && p.x===0 && p.y===0 && stack.some(q=>q.k<p.k &&
          (q.x===0 || q.x+q.width===side) && (q.y===0 || q.y+q.height===side)))continue;
      const end=p.x+p.width;
      for(let x=p.x;x<end;x++) heights[x]+=p.height;
      const oldCorner=cornerLabel;
      if (useSymmetry && p.x===0 && p.y===0)cornerLabel=p.k;
      used[p.id]=1;stack.push(p);
      visit();
      for(let x=p.x;x<end;x++) heights[x]-=p.height;
      stack.pop();used[p.id]=0;cornerLabel=oldCorner;
      if (witness||!exhausted) return;
    }
  }
  if (count.every(v=>v>0))visit();
  return {status:witness?"witness":exhausted?"excluded":"incomplete",stats,witness};
}

function poseDictionary(side,target,sources,radius,slotBoard,symmetry) {
  const labels=target.map(p=>p.k), dict=new Map();
  for(const source of sources)for(const keepCommon of [true,false]) {
    const aligned=slotBoard(side,labels,source,keepCommon);
    for(const p of aligned)for(let dx=-radius;dx<=radius;dx++)for(let dy=-radius;dy<=radius;dy++){
      const x=p.x+dx,y=p.y+dy;
      if(x<0||y<0||x+p.width>side||y+p.height>side)continue;
      for(let mode=0;mode<8;mode++) {
        const [q]=symmetry(side,[{...p,x,y}],mode);
        const key=[q.k,q.x,q.y,q.width].join(",");
        if(!dict.has(key))dict.set(key,q);
      }
    }
  }
  return [...dict.values()];
}
module.exports={solveDictionary,poseDictionary};
