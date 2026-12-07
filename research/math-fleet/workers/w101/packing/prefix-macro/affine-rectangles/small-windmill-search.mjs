// Extends exact-square.mjs, W101 24cd5d7ad362f4f4765b48718c9c764779619b1e.
// The arguments use increasing distinct short sides and original oblong orientations.
// Write s for the least short side. If the next label exceeds s+1, each contacting
// neighbor is longer in both dimensions than the smallest rectangle.
// The four faces of the smallest rectangle are then unsplit. Each neighboring
// rectangle protrudes past precisely one end of its contact, alternating around
// the cycle. W101's smallest-tile windmill argument determines the two cycles.
function supportedSmallArms(side,labels,mask,sky,path,tiny){
 const [,x,y,w,h]=tiny,r=x+w,t=y+h;
 const rest=mask&~1,known=[];
 for(let s=0;s<4;s++){
  known[s]=path.find(q=>{const [,a,b,W,H]=q,R=a+W,T=b+H;return s===0?T===y&&a<r&&R>x:s===1?a===r&&b<t&&T>y:s===2?b===t&&a<r&&R>x:R===x&&b<t&&T>y;});
 }
 for(const clockwise of [true,false]){
  const choices=[];
  for(let face=0;face<4;face++){
   const used=known[face];let support=0;
   for(let i=1;i<labels.length;i++){
    const k=labels[i];if(used?used[0]!==k:!(rest&(1<<i)))continue;
    for(const [W,H]of [[k,k+1],[k+1,k]]){
     let a,b;
     if(face===0){a=clockwise?x:r-W;b=y-H;}
     else if(face===1){a=r;b=clockwise?y:t-H;}
     else if(face===2){a=clockwise?r-W:x;b=t;}
     else{a=x-W;b=clockwise?t-H:y;}
     if(a<0||b<0||a+W>side||b+H>side)continue;
     if(used){if(used[1]===a&&used[2]===b&&used[3]===W&&used[4]===H){support|=1<<i;break;}continue;}
     let vacant=true;for(let j=a;j<a+W;j++)if(sky[j]>b){vacant=false;break;}
     if(vacant){support|=1<<i;break;}
    }
   }
   if(!support)break;choices.push(support);
  }
  if(choices.length<4)continue;
  choices.sort((a,b)=>pop(a)-pop(b));
  function pop(v){let n=0;while(v){v&=v-1;n++;}return n;}
  function distinct(i,used){if(i===4)return true;let options=choices[i]&~used;while(options){const bit=options&-options;if(distinct(i+1,used|bit))return true;options^=bit;}return false;}
  if(distinct(0,0))return true;
 }
 return false;
}
function smallWindmill(side,small,margin,path,trial){
  const tiny=trial[0]===small?trial:path.find(q=>q[0]===small);
  if(!tiny)return true;
  const [,x,y,w,h]=tiny,r=x+w,t=y+h;
  if(x<margin||y<margin||r>side-margin||t>side-margin)return false;
  let chirality=3;
  function neighbor(q){
    if(q[0]===small)return true;const [,a,b,W,H]=q,R=a+W,T=b+H;
    let forward,backward;
    if(T===y&&a<r&&R>x){forward=a===x&&R>r;backward=R===r&&a<x;}
    else if(a===r&&b<t&&T>y){forward=b===y&&T>t;backward=T===t&&b<y;}
    else if(b===t&&a<r&&R>x){forward=R===r&&a<x;backward=a===x&&R>r;}
    else if(R===x&&b<t&&T>y){forward=T===t&&b<y;backward=b===y&&T>t;}
    else return true;
    chirality&=(forward?1:0)|(backward?2:0);return chirality!==0;
  }
  for(const q of path)if(!neighbor(q))return false;
  return neighbor(trial);
}
// Exact unrestricted axis-aligned tiling of an even integer square with distinct O_k.
// Every completion has a unique smallest corner label. D4 symmetry puts that
// tile at (0,0) with its shorter side horizontal; the remaining three corners
// must use larger labels. Each branch therefore suffices without a second pose.
//
// At a local minimum of the occupied skyline the leftmost unfilled cell has
// a forced bottom and left edge. Enumerating both orientations of every
// remaining tile at this cell is complete. At every grid line the lengths
// in a free interval are a sum of one side of each of a subset of the
// remaining rectangles. The subset table includes both allowed orientations.
// Reflection memoization only interchanges the left and right board edges.


export function exactSquareWithSmallWindmill(side,labels,corner,quota=Infinity,useArmSupport=false) {
  if(labels.length>28)throw Error('32-bit label mask exceeded');
  const n=labels.length, full=2**n-1, heights=new Uint16Array(side), path=[];
  if(labels.reduce((a,k)=>a+k*(k+1),0)!==side*side)throw Error('area mismatch');
  const allSums=new Map([[0,1n]]), limit=(1n<<BigInt(side+1))-1n;
  const bits=Array.from({length:side+1},(_,j)=>1n<<BigInt(j)), dead=new Set();
  function sums(mask){
    const known=allSums.get(mask);if(known!==undefined)return known;
    const bit=mask&-mask, k=labels[31-Math.clz32(bit)], prev=sums(mask^bit);
    const result=(prev|(prev<<BigInt(k))|(prev<<BigInt(k+1)))&limit;
    allSums.set(mask,result);return result;
  }
  let nodes=0,cut=false, solution=null;
  function visit(mask) {
    if(!mask){solution=path.slice();return true;}
    if(++nodes>quota){cut=true;return false;}
    const lengths=sums(mask), levels=new Set(), runs=[];
    for(let i=0;i<side;){const h=heights[i];let j=i+1;while(j<side&&heights[j]===h)j++;
      if(!(bits[side-h]&lengths))return false;
      runs.push([i,j,h]);levels.add(h);i=j;
    }
    const orientedOptions=(a,b,h)=>{
      const moves=[];for(let i=0;i<n;i++)if(mask&(1<<i)){
        const k=labels[i],bc=1<<i;for(const [w,t] of [[k,k+1],[k+1,k]]){
          if(w>b-a||t+h>side)continue;
          if(labels[0]+1<labels[1]&&!smallWindmill(side,labels[0],labels[1],path,[k,a,h,w,t]))continue;
          if(useArmSupport&&k===labels[0]&&labels[0]+1<labels[1]&&!supportedSmallArms(side,labels,mask,heights,path,[k,a,h,w,t]))continue;
          if(k<corner && (a===0||a+w===side) && (h===0||h+t===side))continue;
          const after=sums(mask^bc);
          if(!(after&bits[b-a-w])||!(after&bits[side-h-t]))continue;
          moves.push([bc,k,w,t]);
        }
      }
      return moves;
    };
    let moves=null, chosenX,chosenY;
    for(let i=0;i<runs.length;i++){
      const [a,b,h]=runs[i];if(h===side || i>0&&runs[i-1][2]<h || i+1<runs.length&&runs[i+1][2]<h)continue;
      const opts=orientedOptions(a,b,h);
      if(!opts.length)return false;
      if(moves===null||opts.length<moves.length){moves=opts;chosenX=a;chosenY=h;}
    }
    // A horizontal cut at each frontier height contains independent unfilled
    // intervals. The lengths of each interval and their union must be realizable.
    for(const level of levels){
      if(level===side)continue;
      let segment=0,total=0;
      for(const [a,b,h] of runs){
        if(h<=level)segment+=b-a;
        else if(segment){if(!(lengths&bits[segment]))return false;total+=segment;segment=0;}
      }
      if(segment){if(!(lengths&bits[segment]))return false;total+=segment;}
      if(!(lengths&bits[total]))return false;
    }
    const profile=runs.map(([a,b,h])=>String.fromCharCode(b-a,h));
    const f=profile.join(''),r=profile.reverse().join('');
    const key=mask+':'+(f<r?f:r);
    if(dead.has(key))return false;
    for(const [bit,k,w,t] of moves){
      heights.fill(chosenY+t,chosenX,chosenX+w);path.push([k,chosenX,chosenY,w,t]);
      if(visit(mask^bit))return true;
      path.pop();heights.fill(chosenY,chosenX,chosenX+w);if(cut)return false;
    }
    if(dead.size<125000)dead.add(key);
    return false;
  }
  if(labels[0]+1<labels[1]&&corner===labels[0])return {corner,nodes:0,status:'exhausted',tiles:null};
  const idx=labels.indexOf(corner);if(idx<0)throw Error('invalid corner');
  heights.fill(corner+1,0,corner);path.push([corner,0,0,corner,corner+1]);visit(full^(1<<idx));
  return {corner,nodes,status:solution?'found':cut?'limit':'exhausted',tiles:solution};
}


