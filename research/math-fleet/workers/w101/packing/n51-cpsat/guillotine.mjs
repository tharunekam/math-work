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

  const boards = {};
  for (const side of targetSides) {
    boards[side] = squareRoots[side].map(root => {
      const placements=[];
      place(root,0,0,side,side,placements);
      const cells = new Uint8Array(side*side);
      const labels = new Set();
      for (const [k,x,y,w,h] of placements) {
        if (labels.has(k) || Math.min(w,h)!==k || Math.max(w,h)!==k+1 ||
            x<0 || y<0 || x+w>side || y+h>side) throw Error('invalid rectangle');
        labels.add(k);
        for (let t=y;t<y+h;t++) for(let s=x;s<x+w;s++) {
          if(cells[t*side+s]++)throw Error('overlapping placements');
        }
      }
      if(cells.some(v => v!==1))throw Error('uncovered unit cell');
      return {
        smallBoardLabels:[...labels].sort((a,b)=>a-b),
        complement:pieces.map(p=>p[0]).filter(k=>!labels.has(k)),
        placements:placements.sort((a,b)=>a[0]-b[0])
      };
    });
  }
  return {rectangleStates:queue.length, lengthCompatibleJoins:possibleJoins, boards};
}

const pieces = Array.from({length:51}, (_,i)=>[i+1,i+1,i+2]);
const output = allRectangles(pieces,176,[126,176]);
console.log(JSON.stringify(output,null,2));
