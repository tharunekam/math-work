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
import {fileURLToPath} from 'node:url';

export function exactSquare(side,labels,corner,quota=Infinity) {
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
  const idx=labels.indexOf(corner);if(idx<0)throw Error('invalid corner');
  heights.fill(corner+1,0,corner);path.push([corner,0,0,corner,corner+1]);visit(full^(1<<idx));
  return {corner,nodes,status:solution?'found':cut?'limit':'exhausted',tiles:solution};
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const side=Number(process.argv[2]), mask=BigInt('0x'+process.argv[3]), labels=[];
  for(let m=mask,k=1;m;m>>=1n,k++)if(m&1n)labels.push(k);
  const corners=process.argv.length>4?process.argv.slice(4).map(Number):labels;
  for(const k of corners){
    const result=exactSquare(side,labels,k);
    console.log(JSON.stringify(result));
    if(result.status==='found')break;
  }
}
