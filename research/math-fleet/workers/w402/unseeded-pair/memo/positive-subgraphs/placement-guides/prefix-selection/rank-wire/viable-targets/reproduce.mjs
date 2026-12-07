import {readFileSync, writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {guardCandidate} from './guard.mjs';
import {verifyRankCandidate} from '../read-lean.mjs';

const read=path=>readFileSync(new URL(path,import.meta.url),'utf8');
const sha=source=>createHash('sha256').update(source).digest('hex');
const original=read('../candidate.lean'), detail=JSON.parse(read('../source.json'));
if(sha(original)!=='4a11fb21c876bdf8eaecb14ea98b5391fb94ea56d2cf9d2cd1f50efa7d05f0f1')throw Error('original ranked candidate changed');
const result=guardCandidate(original);
if(sha(result)!=='bb3147fb2968dee1e64178b2c6fdb719271a67f21d286e20ac61896bca4f5fae'||Buffer.byteLength(result)!==523957)
  throw Error('guarded source hash mismatch');
if(process.argv[2])writeFileSync(process.argv[2],result);
const physical=read('../physical.mjs'), reader=read('../read-lean.mjs');
if(sha(physical)!=='549117f025ff34d003a53afab1e2fd9f6d7c42aaa24050ccb21c5c38d89296dc' || sha(reader)!=='a0f89e40247ee760078dcb1bda1a3d4fe510de9c9189d43c9afd080e0f1cfde0')
  throw Error('immutable physical reader changed');
const from='function walk(v,seen,left){stats.pruneVisits++;let row=a[v]&~seen;';
const guarded='function walk(v,seen,left){stats.gateEntries=(stats.gateEntries||0)+1;'+
  'if(!(t&~seen)){stats.blockedVisited=(stats.blockedVisited||0)+1;return;}stats.pruneVisits++;let row=a[v]&~seen;';
if(physical.split(from).length!==2 || !result.includes('if withoutBits targets used = 0 then targets else'))
  throw Error('expected matching path guards');
const moduleUrl=source=>'data:text/javascript;base64,'+Buffer.from(source,'utf8').toString('base64');
const dependency=moduleUrl(physical.replace(from,guarded));
const entry=reader.replace("from './physical.mjs';","from '"+dependency+"';");
if(entry===reader)throw Error('missing physical import');
const {verifyRankCandidate:verifyGuarded}=await import(moduleUrl(entry));
const metadata=detail.physical.tables;
const before=verifyRankCandidate(original,metadata), after=verifyGuarded(result,metadata);
const common=['blocks','nodes','ordinary','high','boundary','local','external','maximumBlock',
              'maximumDepth','guidedCalls','rankedPrefixSteps'];
for(const k of common)if(before.traversal[k]!==after.traversal[k])throw Error('traversal differs '+k);
for(const k of Object.keys(before.checks))if(before.checks[k]!==after.checks[k])throw Error('embedding differs '+k);
if(before.traversal.pruneVisits!==5487376||after.traversal.gateEntries!==5296538
  ||after.traversal.pruneVisits!==5182477||after.traversal.blockedVisited!==114061)throw Error('work counts');
console.log(JSON.stringify({source:sha(result),bytes:Buffer.byteLength(result),
  original:before,with_guard:after,strict_kernel_result:'pending'},null,2));
