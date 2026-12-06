import {readFileSync} from 'node:fs';
import {isDeepStrictEqual} from 'node:util';
import {genericCover} from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const expected=JSON.parse(readFileSync(new URL('four-large-mark-curves.json',import.meta.url),'utf8'));
const curves=expected.curves.map(q=>genericCover(q.abc));
if(!isDeepStrictEqual(curves,expected.curves))throw Error('Whole curves changed');
console.log(JSON.stringify({curves:curves.map(q=>({abc:q.abc,marks:q.marks,classes:q.classes.length}))}));
