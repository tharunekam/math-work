import {readFileSync} from 'node:fs';
import {isDeepStrictEqual} from 'node:util';
import {genericCover} from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const e=JSON.parse(readFileSync(new URL('two-deep-complete.json',import.meta.url),'utf8'));
const curves=e.curves.map(r=>genericCover(r.abc));
if(!isDeepStrictEqual(curves,e.curves))throw Error('Complete integral set changed');
console.log(JSON.stringify(curves.map(r=>({abc:r.abc,marks:r.marks,classes:r.classes.length}))));
