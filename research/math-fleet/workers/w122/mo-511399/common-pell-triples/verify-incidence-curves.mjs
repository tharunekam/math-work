import {readFileSync} from 'node:fs';
import {isDeepStrictEqual} from 'node:util';
import {genericCover} from '../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const expected=JSON.parse(readFileSync(new URL('five-incidence-complete.json',import.meta.url),'utf8'));
const rows=expected.curves.map(r=>genericCover(r.abc));
if(!isDeepStrictEqual(rows,expected.curves))throw Error('A complete curve differs');
console.log(JSON.stringify({curves:rows.map(q=>({abc:q.abc,classes:q.classes.length,marks:q.marks}))}));
