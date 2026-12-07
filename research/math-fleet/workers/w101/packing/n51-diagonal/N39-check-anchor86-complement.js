#!/usr/bin/env node
"use strict";
// Exact geometric search for the complement of the coordinate-verified N=39, side-86 anchor.
// At each node, the lowest unfilled row has a leftmost empty cell. Any completing
// tile covering it must start exactly there: all cells below it are filled, and
// the cell immediately to its left is filled or outside the board. Try every fitting
// tile in both orientations. A symmetry may put the smallest corner label at the
// lower left and its shorter side along the bottom edge. Each unfilled interval in
// any horizontal or vertical line must be a sum of the remaining labels' possible
// widths or heights, using each label at most once. Testing the skyline's different
// levels suffices because intervals only change there. A cached state is identified
// by its first corner label, its remaining inventory and its entire ordered skyline.

function solveSegments(side, numbers, nodeLimit = Infinity, corner = 0) {
  const n = numbers.length, all = (1 << n) - 1;
  if (numbers.reduce((a,k) => a+k*(k+1),0) !== side*side) throw Error("Area mismatch");
  const words = Math.floor(side/32)+1, reach = new Uint32Array((all+1)*words);
  reach[0]=1;
  function has(mask, value) {return (reach[mask*words+(value>>>5)] >>> (value&31))&1;}
  for(let mask=1;mask<=all;mask++){
    const l=mask&-mask, i=31-Math.clz32(l), off=(mask-l)*words,to=mask*words;
    for(let j=0;j<words;j++){
      let v=reach[off+j];
      for(let size=numbers[i];size<=numbers[i]+1;size++){
        const k=j-(size>>>5), shift=size&31;
        if(k>=0)v|=reach[off+k]<<shift;
        if(k>0&&shift)v|=reach[off+k-1]>>>(32-shift);
      }
      reach[to+j]=v;
    }
  }
  const stack=[], cache=new Set(), byCorner={};
  let calls=0,solution=null,stopped=false;
  // Each segment contains its width followed by the height of its filled prefix.
  function visit(rem,sky) {
    if(!rem){solution=stack.map(p=>p.slice());return true;}
    if(++calls>nodeLimit){stopped=true;return false;}
    let pivot=0,x=0,left=0,y=side;
    for(let j=0;j<sky.length;j+=2){
      const h=sky[j+1];if(!has(rem,side-h))return false;
      if(h<y){pivot=j;x=left;y=h;}
      left+=sky[j];
    }
    const width=sky[pivot];
    for(let j=0;j<sky.length;j+=2){
      const h=sky[j+1];if(h===side)continue;
      let seen=false;for(let k=1;k<j;k+=2){if(sky[k]===h){seen=true;break;}}
      if(seen)continue;
      let span=0;
      for(let k=0;k<=sky.length;k+=2){if(k<sky.length&&sky[k+1]<=h){span+=sky[k];}
        else if(span){if(!has(rem,span))return false;span=0;}}
    }
    let key;
    if(stack.length>=3&&cache.size<300000){
      key=String(stack[0][0])+":"+String(rem)+":"+String.fromCharCode(...sky);if(cache.has(key))return false;
    }
    for(let i=n-1;i>=0;i--){
      const b=1<<i;if(!(rem&b))continue;const k=numbers[i];
      if(!stack.length&&corner&&corner!==k)continue;
      for(let rot=0;rot<=1;rot++){
        if(!stack.length&&rot)continue;
        const w=k+rot,h=k+1-rot;
        if(w>width||y+h>side)continue;
        if(stack.length&&k<stack[0][0]&&(x===0||x+w===side)&&(y===0||y+h===side))continue;
        if(!has(rem-b,width-w)||!has(rem-b,side-y-h))continue;
        const next=sky.slice(0,pivot);
        function push(width,height){if(!width)return;if(next.length&&next[next.length-1]===height)next[next.length-2]+=width;else next.push(width,height);}
        push(w,y+h);push(width-w,y);
        for(let j=pivot+2;j<sky.length;j+=2)push(sky[j],sky[j+1]);
        const before=calls;
        stack.push([k,x,y,w,h]);const yes=visit(rem-b,next);stack.pop();
        if(!stack.length)byCorner[k]=calls-before;
        if(yes)return true;if(stopped)return false;
      }
    }
    if(key!==undefined)cache.add(key);return false;
  }
  visit(all,[side,0]);
  return {side,numbers,calls,complete:!stopped,solution,byCorner};
}

function residualPartitions(numbers) {
  const all = (1 << numbers.length) - 1;
  const area = new Uint32Array(all + 1);
  const candidates = Array.from({length: numbers.length}, () => []);
  const sides = new Map();
  for (let mask = 1; mask <= all; mask++) {
    const bit = mask & -mask;
    const index = 31 - Math.clz32(bit);
    area[mask] = area[mask - bit] + numbers[index] * (numbers[index] + 1);
    const side = Math.floor(Math.sqrt(area[mask]));
    if (side * side !== area[mask]) continue;
    if (numbers.some((n,i) => (mask & (1 << i)) && n + 1 > side)) continue;
    sides.set(mask, side);
    if (mask === all) continue;
    for (let i = 0; i < numbers.length; i++)
      if (mask & (1 << i)) candidates[i].push(mask);
  }
  // Assign the least remaining label to its board, counting each partition once.
  const ways = new Map([[0, 1]]);
  function count(mask) {
    if (ways.has(mask)) return ways.get(mask);
    let n = 0;
    const first = 31 - Math.clz32(mask & -mask);
    for (const board of candidates[first])
      if ((mask & board) === board) n += count(mask ^ board);
    ways.set(mask, n);
    return n;
  }
  const partitions = count(all);
  const groups = new Map(), participating = new Set();
  function record(mask, depth) {
    if (!mask) {
      groups.set(depth, (groups.get(depth) || 0) + 1);
      return;
    }
    const first = 31 - Math.clz32(mask & -mask);
    for (const board of candidates[first]) {
      if ((mask & board) !== board || !count(mask ^ board)) continue;
      participating.add(board);
      record(mask ^ board, depth + 1);
    }
  }
  record(all, 0);
  return { squareSubsets: sides.size, partitions, bySize: Object.fromEntries(groups),
    candidates: Array.from(participating, mask => [mask, sides.get(mask)]) };
}

function checkedWitness(result) {
  if (!result.solution) return false;
  const {side, numbers, solution} = result;
  const labels = solution.map(r => r[0]).sort((a,b) => a-b);
  if (labels.join() !== numbers.slice().sort((a,b) => a-b).join()) return false;
  const cells = new Uint8Array(side * side);
  for (const [k,x,y,w,h] of solution) {
    if (Math.min(w,h) !== k || Math.max(w,h) !== k+1 || x < 0 || y < 0 ||
        x+w > side || y+h > side) return false;
    for (let j=y; j<y+h; j++) for (let i=x; i<x+w; i++)
      if (cells[j*side + i]++) return false;
  }
  return cells.every(n => n === 1);
}

function inspectAnchor() {
  const residual = [3,4,12,15,16,20,23,24,26,27,28,29,31,32,33,34,35,36,39];
  const residualMask = residual.reduce((a,n) => a | (1n << BigInt(n-1)), 0n);
  if (residualMask !== 0x4fdec8c80cn ||
      (residualMask ^ ((1n<<39n)-1n)) !== 0x30213737f3n) throw Error("Wrong inventory");
  const control = solveSegments(16, [2,3,4,5,6,7,9]);
  if (!checkedWitness(control)) throw Error("The side-16 positive control failed");
  const {candidates, ...area} = residualPartitions(residual);
  const pieces = candidates.map(([mask,side]) => {
    const labels = residual.filter((_,i) => mask & (1<<i));
    const r = solveSegments(side,labels);
    return {mask:mask.toString(16),side,labels,nodes:r.calls,complete:r.complete,solution:r.solution};
  });
  const square = solveSegments(118, residual);
  if (square.solution && !checkedWitness(square)) throw Error("Invalid 118-square witness");
  return {anchor:{prefix:39,side:86,mask:"0x30213737f3",
    coordinatesCommit:"531912cbeefa3a0b5ec3f22c7d050c4db0099131"},
    residualMask:"0x4fdec8c80c",control,area,partitionsTested:pieces.length,
    smallBoardNodes:pieces.reduce((a,p) => a+p.nodes,0),pieces,square};
}

console.log(JSON.stringify(inspectAnchor(), null, 2));
