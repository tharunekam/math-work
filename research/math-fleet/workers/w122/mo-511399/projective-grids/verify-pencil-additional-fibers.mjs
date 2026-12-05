import {readFileSync} from 'node:fs';
import {genericCover} from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const sources=JSON.parse(readFileSync(new URL('pencil-additional-fibers.json',import.meta.url),'utf8'));
const counts={}, verified=[];
for (const row of sources) {
  const result=genericCover(row.abc);
  const marks=result.marks.map(pair=>pair[0]);
  if (String(marks)!==String(row.marks)) {
    throw Error('Input set mismatch for '+row.abc);
  }
  counts[marks.length]=(counts[marks.length]||0)+1;
  verified.push({abc:row.abc,marks,classes:result.classes});
}
if (sources.length!==506 || counts[3]!==505 || counts[4]!==1) {
  throw Error('Census size mismatch');
}
console.log(JSON.stringify({curves:sources.length,counts,verified}));
