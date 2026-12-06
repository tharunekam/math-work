import {readFileSync} from 'node:fs';
import {isDeepStrictEqual} from 'node:util';
import {genericCover} from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const expected=JSON.parse(readFileSync(new URL('five-wide-complete.json',import.meta.url),'utf8'));
const curves=expected.curves.map(q=>genericCover(q.abc));
if(!isDeepStrictEqual(expected.curves,curves))throw Error('Full positive inputs changed');
console.log(JSON.stringify({curves:curves.map(r=>({abc:r.abc,marks:r.marks,classes:r.classes.length}))}));
