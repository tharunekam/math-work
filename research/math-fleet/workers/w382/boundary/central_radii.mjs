/** Recompute the least symmetric interval around the central cut which must
 * already contain a progression in every pair of dense 45-site half-sets. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalWords} from '../census/physical_words.mjs';
import {matrixColumns,matrixCover} from './matrix_cover.mjs';

export function replay(p) {
  assert([21,22].includes(p));
  const original=JSON.parse(readFileSync(new URL('matrix/minimum-central-radii.json',import.meta.url)))[p];
  const right=[];physicalWords(22,w=>right.push(w)); assert.equal(right.length,265779);
  const left=new Float64Array(p===21?8281508:265779);let at=0;
  physicalWords(p,w=>left[at++]=w);assert.equal(at,left.length);left.sort();
  const width=original.smallest_symmetric_radius;
  const result=matrixCover(left,matrixColumns(right,width),width);
  const {closed,remaining,...stats}=result;assert.equal(remaining.length,0);
  assert.deepEqual({...stats,terminal_prefixes:closed.length},original.upper_partition);
  const [w,v]=original.original_pair_below_threshold;
  assert(left.includes(w) && right.includes(v));
  const both=BigInt(w)|(BigInt(v)<<45n);
  function progressions(radius){
    const rows=[];
    for(let d=1;3*d<90;d++)for(let j=45-radius;j+3*d<45+radius;j++)
      if([0,1,2,3].every(i=>!!(both&(1n<<BigInt(j+i*d)))))rows.push([j,d]);
    return rows;
  }
  assert.deepEqual(progressions(width-1),[]);
  assert.deepEqual(progressions(width),original.first_new_progressions);
  assert(original.first_new_progressions.length>0);
  return {left_size:p,right_size:22,smallest_radius:width,first_missing_width:2*(width-1),
    pair_witness:[w,v],first_progressions:progressions(width)};
}
if(process.argv[1]===fileURLToPath(import.meta.url))console.log(JSON.stringify(replay(Number(process.argv[2]))));
