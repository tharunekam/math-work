// Assemble a square with one, two, or three actual rectangular leaves.
// An outer straight cut separates one leaf because there are at most three.
// The other part is a single leaf or the union of two rectangles across a cut.
export function assembleThreeLeaves(raw, n, minimumLabel, maximumSide, known, tileKind="oblong") {
  if(tileKind!=="oblong"&&tileKind!=="domino")throw Error("Unsupported tile family");
  const longer=k=>tileKind==="domino"?2*k:k+1;

  const lower=(1n<<BigInt(minimumLabel-1))-1n, target=(1n<<BigInt(n))-1n;
  const types=new Map(), leaves=new Map(), winners=new Map();
  function shape(w,h){return Math.min(w,h)+"/"+Math.max(w,h);}
  function add(w,h,m){
    const type=shape(w,h),key=type+"/"+m;
    if(!m||(m&~target)||Math.max(w,h)>maximumSide||leaves.has(key))return;
    const leaf={w:Math.min(w,h),h:Math.max(w,h),m,high:!!(m&~lower)};
    leaves.set(key,leaf);if(!types.has(type))types.set(type,[]);types.get(type).push(leaf);
  }
  for(let k=1;k<=n;k++)add(k,longer(k),1n<<BigInt(k-1));
  for(const [w,h,m] of raw)add(w,h,BigInt("0x"+m));
  let comparisons=0,joins=0,covered=0;
  function accept(m,side,arrangement){
    joins++;
    if(known.has(m)){covered++;return;}
    if(!winners.has(m))winners.set(m,{mask:m.toString(16),side,leaves:arrangement.map(([r,x,y,w,h])=>[r.m.toString(16),x,y,w,h])});
  }
  for(const outerGroup of types.values()){
    const {w:short,h:side}=outerGroup[0];
    if(short===side){for(const leaf of outerGroup)if(leaf.high)accept(leaf.m,side,[[leaf,0,0,side,side]]);continue;}
    const rest=side-short;
    for(const a of outerGroup)for(const b of types.get(shape(rest,side))||[]){
      comparisons++;if((a.m&b.m)||!(a.high||b.high))continue;
      accept(a.m|b.m,side,[[a,0,0,side,short],[b,0,short,side,rest]]);
    }
    function split(w1,h1,w2,h2,x2,y2){
      const left=types.get(shape(w1,h1)),right=types.get(shape(w2,h2));
      if(!left||!right)return;
      for(let i=0;i<left.length;i++){
        const b=left[i];
        for(let j=left===right?i+1:0;j<right.length;j++){
          const c=right[j];comparisons++;if(b.m&c.m)continue;
          const bc=b.m|c.m,bothLow=!b.high&&!c.high;
          for(const a of outerGroup){
            comparisons++;if((bothLow&&!a.high)||(a.m&bc))continue;
            accept(a.m|bc,side,[[a,0,0,side,short],[b,0,short,w1,h1],[c,x2,short+y2,w2,h2]]);
          }
        }
      }
    }
    for(let cut=1;cut<=side-cut;cut++)split(cut,rest,side-cut,rest,cut,0);
    for(let cut=1;cut<=rest-cut;cut++)split(side,cut,side,rest-cut,0,cut);
  }
  return {n,minimumLabel,maximumSide,sourceLeaves:leaves.size,orientedShapes:types.size,
    comparisons,joins,previous:covered,positive:[...winners.values()]};
}

// Expand a rectangular recipe, transpose each leaf as required, and verify
// the entire square by exact per-tile bounds, disjointness, area and inventory.
export function verifyThreeLeafSquare(result, rectangularSources, tileKind="oblong") {
  if(tileKind!=="oblong"&&tileKind!=="domino")throw Error("Unsupported tile family");
  const longer=k=>tileKind==="domino"?2*k:k+1;

  const shape=(w,h)=>Math.min(w,h)+"/"+Math.max(w,h);
  const placements=[], side=result.side;
  for(const [mask,left,bottom,w,h] of result.leaves){
    const bits=BigInt("0x"+mask), source=rectangularSources.get(shape(w,h)+"/"+mask);
    let geometry;
    if(source){const [sw,sh,,tiles]=source;
      geometry=tiles.map(([k,x,y,f])=>[k,x,y,f?longer(k):k,f?k:longer(k)]);
      if(sw!==w){if(sh!==w||sw!==h)throw Error("Unsupported leaf orientation");
        geometry=geometry.map(([k,x,y,tw,th])=>[k,y,x,th,tw]);}
    }else{
      if((bits&(bits-1n))!==0n||Math.min(w,h)!==bits.toString(2).length||Math.max(w,h)!==longer(Math.min(w,h)))throw Error("Missing leaf coordinates");
      geometry=[[Math.min(w,h),0,0,w,h]];
    }
    for(const [k,x,y,tw,th] of geometry)placements.push([k,x+left,y+bottom,tw,th]);
  }
  let area=0,used=0n;
  for(let i=0;i<placements.length;i++){
    const [k,x,y,w,h]=placements[i],bit=1n<<BigInt(k-1);
    if([x,y,w,h,k].some(v=>!Number.isInteger(v))||k<1||x<0||y<0||x+w>side||y+h>side||Math.min(w,h)!==k||Math.max(w,h)!==longer(k)||(bit&used))throw Error("Invalid oblong");
    for(let j=0;j<i;j++){const [,u,v,p,q]=placements[j];if(x<u+p&&u<x+w&&y<v+q&&v<y+h)throw Error("Overlapping oblongs");}
    area+=w*h;used|=bit;
  }
  if(area!==side*side||used.toString(16)!==result.mask)throw Error("Incorrect coverage or label inventory");
  return placements;
}