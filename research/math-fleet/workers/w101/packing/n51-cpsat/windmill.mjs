// Search a square floorplan consisting of five guillotine rectangles in a
// windmill. Enumerate all guillotine rectangle states with any subset of raw
// oblongs, then group by exact oriented dimensions. On a side S board the five
// rectangles occupy [0,b]x[0,c], [b,S]x[0,d], [0,a]x[c,S],
// [a,S]x[d,S] and [a,b]x[c,d], for 0<a<b<S and 0<c<d<S. Reflection
// realizes the other chirality. A group-wide mandatory-label intersection only
// prunes impossible combinations; actual masks are required disjoint at all
// five choices. The solution limit is explicit in the output.
// Run with `node guillotine.mjs`. This exhausts guillotine dissections for one
// or both square boards. A nonguillotine board can still tile successfully.
function wholeWindmill(pieces, maximumSide, targetSides, stopAt) {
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

  function place(root, x, y, width, height, output) {
    const node = queue[root];
    if (Math.min(width,height)!==node.width || Math.max(width,height)!==node.height) {
      throw Error('child rectangle has incompatible dimensions');
    }
    if (node.left < 0) {
      output.push([pieces[root][0],x,y,width,height]);
      return;
    }
    const left = queue[node.left], common = node.common;
    const extent = left.width === common ? left.height : left.width;
    if (height === common) {
      place(node.left,x,y,extent,height,output);
      place(node.right,x+extent,y,width-extent,height,output);
    } else {
      place(node.left,x,y,width,extent,output);
      place(node.right,x,y+extent,width,height-extent,output);
    }
  }

  const side=maximumSide,byDim=new Map(),byWidth=Array.from({length:side+1},()=>[]),byHeight=Array.from({length:side+1},()=>[]);
  const key=(w,h)=>w*(side+1)+h;
  function enlist(i,w,h){const k=key(w,h), m=queue[i].mask;let a=byDim.get(k);if(!a){a={w,h,must:m,items:[]};byDim.set(k,a);byWidth[w].push(a);byHeight[h].push(a);}
    a.must &=m; a.items.push(i);}
  for(let i=0;i<queue.length;i++){const {width,height}=queue[i];enlist(i,width,height);if(width!==height)enlist(i,height,width);}
  let possible=0,geometry=0,nodes=0,sols=0;const solutions=[],sets=new Set(),labels=pieces.map(p=>p[0]);
  let cells;const chosen=new Int32Array(5);
  function assign(groups,index,mask){if(index===5){
    if(sets.has(mask))return;sets.add(mask);sols++;const placements=[];
    for(let v=0;v<5;v++){const [g,x,y]=groups[v];place(chosen[v],x,y,g.w,g.h,placements);}
    solutions.push({complement:labels.filter((k,i)=>!(mask & (1n<<BigInt(i)))),placements});return;
    }
    nodes++;const g=groups[index][0];for(const i of g.items){const m=queue[i].mask;if(mask&m)continue;chosen[index]=i;assign(groups,index+1,mask|m);if(solutions.length>=stopAt)return;}
  }
  for(let b=1;b<side;b++)for(const lo of byWidth[b]){const c=lo.h;if(c>=side)continue;
    for(const ri of byWidth[side-b]){const d=ri.h;if(d<=c||d>=side||lo.must&ri.must)continue;const two=lo.must|ri.must;
      for(const le of byHeight[side-c]){const a=le.w;if(a>=b||le.must&two)continue;
        const to=byDim.get(key(side-a,side-d)),ce=byDim.get(key(b-a,d-c));if(!to||!ce)continue;geometry++;
        const three=two|le.must;if(to.must&three||ce.must&(three|to.must))continue;possible++;
        const groups=[[lo,0,0],[ri,b,0],[le,0,c],[to,a,d],[ce,a,c]].sort((u,v)=>u[0].items.length-v[0].items.length);
        assign(groups,0,0n);if(solutions.length>=stopAt)return {types:byDim.size,geometry,possible,nodes,solutions,complete:false};
      }
    }
  }
  return {types:byDim.size,geometry,possible,nodes,solutions,complete:true};
}
const pieces=Array.from({length:51},(_,i)=>[i+1,i+1,i+2]);
const side=Number(process.argv[2]||176),stopAt=Number(process.argv[3]||40);
if(!Number.isInteger(side)||side<1||!Number.isSafeInteger(stopAt)||stopAt<1)throw Error('expected positive SIDE and SOLUTION_LIMIT');
const result=wholeWindmill(pieces,side,[],stopAt);
for(const solution of result.solutions){
  const cells=new Uint8Array(side*side), used=new Set();
  for(const [k,x,y,w,h] of solution.placements){
    if(used.has(k)||Math.min(w,h)!==k||Math.max(w,h)!==k+1||
        x<0||y<0||x+w>side||y+h>side)throw Error('bad placement');
    used.add(k);
    for(let row=y;row<y+h;row++)for(let col=x;col<x+w;col++){
      if(cells[side*row+col]++)throw Error('overlap');
    }
  }
  if(cells.some(x=>x!==1))throw Error('uncovered cell');
  if(solution.complement.some(k=>used.has(k))||used.size+solution.complement.length!==51)throw Error('bad allocation');
}
console.log(JSON.stringify(result,null,2));
