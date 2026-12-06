import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {inputs} from '../search-optional.mjs';
import {local153} from './signed-native-after-153.mjs';
import {primaryPhysical} from './verify-primary-physical-third.mjs';
import {solveMarkedIntersection} from '../../fragment-intersection/search-fragment-intersections.mjs';
import {verifyMarkedLeaf} from '../../fragment-intersection/verify-fragment-contradiction.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const sha=b=>createHash('sha256').update(b).digest('hex');

export function trialSingleIntersection(g,flags,positives,primary,negative,family,solve,verify) {
 const [d,t]=family,{rep,opp,add,sub}=g,axes=[...new Set(t?[d,rep[add(d,t)],rep[sub(d,t)]]:[d])].sort((a,b)=>a-b),table=g.D.slice();
 if(d!==axes[0])throw Error('Orbit representative not canonical');
 for(const a of axes){if(table[a]>=0&&table[a]!==t)throw Error('Conflicting physical input');table[a]=table[opp[a]]=t;}
 // A signed line need not determine all 13 entries of its vector host.
 // The original primary plane is the only fixed vector host used here.
 const env={G:g,bare:flags,positives,primary,secondary:[],baseDefects:table,p1Outside:new Set(),negative};
 const result=solve(env,0,0);
 if(result.status==='excluded')return {d,t,axes,proof:result,checked:verify(env,result)};
 return {d,t,axes,bounded:result};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [rel]=process.argv.slice(2),r=read(rel),k=r.primary,E=inputs(k),g={...E.G,F:3481,D:E.baseDefects};
 const flags=primaryPhysical(k),prior=local153(k,g),targets=read('./after-153/native19-single-orbits-'+k+'.json').census.unclassified;
 assert.equal(sha(flags),r.primary_flags);assert.equal(sha(prior.mask),r.signed_input);
 const positives=Array.from({length:g.F},(_,f)=>{const a=[];for(let x=0;x<g.N;x++)if(flags[f*g.N+x]===1)a.push(x);return a;});
 const fresh=targets.slice(r.from,r.to).map(family=>trialSingleIntersection(g,flags,positives,E.primary,prior.mask,family,solveMarkedIntersection,verifyMarkedLeaf));
 assert.deepEqual(fresh,r.results);
 console.log(JSON.stringify({k,from:r.from,to:r.to,exclusions:fresh.filter(x=>x.proof).length}));
}
