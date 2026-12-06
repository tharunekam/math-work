function visitSuffix(side,ks,offset,visit){ const n=ks.length,c=Array.from({length:n+1},()=>new Float64Array(side+1)); c[n][0]=1;for(let i=n-1;i>=0;--i){for(let d=0;d<=side;++d){c[i][d]=c[i+1][d]+(d>=ks[i]?c[i+1][d-ks[i]]:0)+(i+1<n&&d>ks[i]?c[i+1][d-ks[i]-1]:0);}}
 const selected=[],widths=[];let passed=0;function walk(at,gap){if(!gap){if(offset){--offset;return;}++passed;visit(selected,widths);return;}for(let i=at;i<n;++i){if(ks[i]>gap)break; for(let w=ks[i];w<=ks[i]+(i+1<n);++w){if(w>gap)continue;const count=c[i+1][gap-w];if(offset>=count){offset-=count;continue;}selected.push(i);widths.push(w);walk(i+1,gap-w);selected.pop();widths.pop();}}}walk(0,side);return [passed,c[0][side]];}

function realizeAxis(side,schedule) {
 const height=new Int16Array(side),groups=Array.from({length:side},()=>[]);
 schedule.forEach((rectangle,i)=>groups[rectangle[1]].push(i));
 const used=new Array(schedule.length).fill(false),out=[],dead=new Set();let nodes=0;
 function search(left,mask) {
  nodes++;
  if(!left)return height.every(v=>v===side);
  let x=0;
  for(let j=1;j<side;j++)if(height[j]<height[x])x=j;
  const y=height[x];if(y===side)return false;
  let end=x+1;while(end<side&&height[end]===y)end++;
  const key=mask.toString(36)+":"+String.fromCharCode(...height);if(dead.has(key))return false;
  for(const i of groups[y]){
   if(used[i])continue;
   const [k,start,w,h]=schedule[i];
   if(w>end-x)continue;
   used[i]=true;for(let j=x;j<x+w;j++)height[j]+=h;out.push([k,x,y,w,h]);
   if(search(left-1,mask|1n<<BigInt(i)))return true;
   out.pop();for(let j=x;j<x+w;j++)height[j]-=h;used[i]=false;
  }
  dead.add(key);return false;
 }
 const found=search(schedule.length,0n);
 return {nodes,placements:found?out:null};
}

function makeOppositeProjection(side,labels,realize){const n=labels.length,mid=n>>1,rad=2**mid,flen=2**(n-mid),full=2**n-1,allBits=(1n<<BigInt(side+1))-1n;
const shifts=labels.map(BigInt),shiftW=Array.from({length:side+1},(_,i)=>BigInt(side-i)),powers=Array.from({length:n},(_,i)=>2**i);
function half(offset,length,fromTop){const h=new Array(2**length);h[0]=fromTop?1n<<BigInt(side):1n;for(let m=1;m<h.length;++m){const b=m&-m,i=31-Math.clz32(b)+offset,s=shifts[i],prev=h[m-b];h[m]=fromTop?(prev|(prev>>s)|(i+1===n?0n:(prev>>(s+1n)))):((prev|(prev<<s)|(i+1===n?0n:(prev<<(s+1n))))&allBits);}return h;}
const low=half(0,mid,false),high=half(mid,n-mid,true);
function reaches(mask,w){return w>=0&&w<=side&&!!(low[mask%rad]&(high[Math.floor(mask/rad)]>>shiftW[w]));}

 const cacheByMinimum=new Map();
 return function(first,symmetricBoundaryMin,cap,deadLimit=35000){const releases=new Int16Array(side+1),schedule=[];let rem0=full,axis=0,geonodes=0,nodes=0,hits=0,upperRejected=0,limited=false,witness=null;if(!cacheByMinimum.has(symmetricBoundaryMin))cacheByMinimum.set(symmetricBoundaryMin,new Set());const dead=cacheByMinimum.get(symmetricBoundaryMin);
 const lowerEnd=labels.findIndex(k=>k>=symmetricBoundaryMin),boundaryScale=2**(lowerEnd<0?n:lowerEnd);
 for(const [k,w,h] of first){const i=labels.indexOf(k);if(i<0||!(Math.floor(rem0/powers[i])%2)||k!==Math.min(w,h)||Math.abs(w-h)!==1||i===n-1&&w!==k)throw Error("boundary");schedule.push([k,0,w,h]);releases[h]+=w;rem0-=powers[i];}
 function advance(prev,rem){if(++nodes>cap){limited=true;return false;}let y=prev+1;while(y<side&&!releases[y])++y;
  if(y===side){if(rem||releases[side]!==side)return false;++axis;const g=realize(side,schedule);geonodes+=g.nodes;if(g.placements){witness=g.placements;return true;}return false;}
  if(!rem)return false;const i=Math.floor(Math.log2(rem));if(y+labels[i]+Number(i+1===n)>side)return false;
  if(!reaches(rem-rem%boundaryScale,side-releases[side])){upperRejected++;return false;}
  let required=0,key=rem+":"+y+":";for(let j=y;j<side;++j)if(releases[j]){required+=releases[j];if(!reaches(rem,required))return false;key+=String.fromCharCode(j,releases[j]);}key+=String.fromCharCode(side,releases[side]);
  if(dead.has(key)){++hits;return false;}
  function fill(origin,gap,left,choose){ if(!gap)return advance(y,left);if(!reaches(choose,gap))return false;
   let allowed=choose;for(let i=origin;i<n;++i){const b=powers[i];if(!(Math.floor(allowed/b)%2))continue;allowed-=b;const k=labels[i];if(k>gap)break;
    for(let w=k;w<=k+(i+1<n);++w){const h=2*k+1-w;if(w>gap||y+h>side||y+h===side&&k<symmetricBoundaryMin)continue;
     schedule.push([k,y,w,h]);releases[y+h]+=w;const ok=fill(i+1,gap-w,left-b,allowed);releases[y+h]-=w;schedule.pop();if(ok)return true;if(limited)return false;}
   }return false;}
  const axisBefore=axis,ok=fill(0,releases[y],rem,rem);if(!ok&&!limited&&axisBefore===axis&&dead.size<deadLimit)dead.add(key);return ok;
 }
 const positive=advance(0,rem0);return {status:positive?"witness":limited?"partial":"excluded",nodes,axis,geonodes,upperRejected,hits,witness};
}}


export function project(side,labels,start=0,limit=Infinity,perBoundary=2000000) {
  const solve=makeOppositeProjection(side,labels,realizeAxis),stop={},end=start+limit;
  let examined=0,nodes=0,projections=0,coordinateNodes=0,witness=null,finished=true;
  const incomplete=[],surviving=[];
  try {
    visitSuffix(side,labels,start,(ids,widths)=>{
      const row=ids.map((i,j)=>[labels[i],widths[j],2*labels[i]+1-widths[j]]);
      const r=solve(row,row[0][0],perBoundary),ordinal=start+examined;
      examined++;nodes+=r.nodes;projections+=r.axis;coordinateNodes+=r.geonodes;
      if(r.status==="partial")incomplete.push(ordinal);
      if(r.axis)surviving.push([ordinal,r.axis,r.geonodes]);
      if(r.witness)witness=r.witness;
      if(witness||start+examined>=end){finished=false;throw stop}
    });
  }catch(e){if(e!==stop)throw e}
  return {start,examined,finished,nodes,projections,coordinateNodes,incomplete,surviving,witness};
}
