import {readFileSync} from 'node:fs';
import {isDeepStrictEqual} from 'node:util';
import {genericCover} from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';

const receipt=JSON.parse(readFileSync(new URL('further-four-complete.json',import.meta.url),'utf8'));
const curves=receipt.curves.map(row=>genericCover(row.abc));
if(!isDeepStrictEqual(curves,receipt.curves))throw Error('Complete fibers changed');
console.log(JSON.stringify({completeCurves:curves.length,curves:curves.map(q=>({abc:q.abc,marks:q.marks,classes:q.classes.length}))}));
