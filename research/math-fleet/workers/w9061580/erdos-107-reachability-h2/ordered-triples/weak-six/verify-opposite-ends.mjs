import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {weakSixSystem} from './formula.mjs';
import {solveCNF} from '../../solve.mjs';
import {verifyRUP} from '../../check-rup.mjs';
import {twoSidedBridge,bridgeRow} from './opposite-ends.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const rows=read('../fifteen.json'),cases=read(process.argv[2]||'opposite-ends-word-cases.json');const C=twoSidedBridge(15,weakSixSystem);assert.deepEqual([C.vars,C.clauses.length],[2853,21545]);const words=rows.map(r=>r[0]);for(const [i,w,cap,expected] of cases){assert.equal(words[i],w);const replay=bridgeRow(C,w,solveCNF,verifyRUP,cap);assert.equal(replay[1],true);assert.deepEqual(replay,expected);}console.log(JSON.stringify({wordSectors:cases.length,variables:C.vars,clauses:C.clauses.length}));