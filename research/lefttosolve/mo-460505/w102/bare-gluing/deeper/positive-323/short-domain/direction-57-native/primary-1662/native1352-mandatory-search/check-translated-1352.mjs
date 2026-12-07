import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { dirname } from 'node:path';
import { readFileSync } from 'node:fs';
import { fileURLToPath,pathToFileURL } from 'node:url';
import { loadEnvironment } from './screen-required-1352.mjs';
export const createTranslatedChecker = (G,m,fetchSource,sha)=>{
 const wanted=['solveMarkedIntersection','verifyMarkedLeaf'];
 const pick=n=>{const [name,file,len,digest]=m.find(r=>r[0]===n),s=fetchSource(file),idx=s.indexOf('export function '+name+'(');const body=s.slice(idx,idx+len);if(idx<0||sha(Uint8Array.from(body,c=>c.charCodeAt(0)))!==digest)throw Error('unverified geometric checker '+n);return new Function(body.replace('export ','')+';return '+name)()};
 const solve=pick(wanted[0]),verify=pick(wanted[1]),negative=G.bans[0].slice();for(const b of G.bans.slice(1))for(let i=0;i<b.length;i++)negative[i]|=b[i];
 return hosts=>{const tables=hosts.map(k=>G.bank.get(k)),baseDefects=G.D.slice();
 for(const row of tables.slice(2))for(const [d,t] of row){if(baseDefects[d]>=0&&baseDefects[d]!==t)throw Error('inconsistent fixed signed input');baseDefects[d]=baseDefects[G.opp[d]]=t;}
 const env={G,bare:G.flags,positives:G.positives,primary:tables[0],secondary:tables[1],baseDefects,p1Outside:new Set(),negative};
 const record=solve(env,0,0,{roundLimit:24});if(record.status==='excluded')return {proof:record,checked:verify(env,record)};
 return {status:'bounded',additions:record.additional,members:record.derived_memberships,limit:!!record.round_limit};};
};
export function getTranslatedRunner(G){
 const rows=[["solveMarkedIntersection","../../../fragment-intersection/search-fragment-intersections.mjs",4740,"2daaa5a84b237d2ac8f3fde41925f911eb51f83d3caba5753ba22aa24e9a1fe8"],["verifyMarkedLeaf","../../../fragment-intersection/verify-fragment-contradiction.mjs",2996,"c0a560e0f0331be58ce09278253c3a9da2251c9327ff8dee2bf80a81971d5d2f"]];
 const root=execFileSync('git',['-C',dirname(fileURLToPath(import.meta.url)),'rev-parse','--show-toplevel'],{encoding:'utf8'}).trim();
 const base='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/fragment-intersection/';const pin='e1b2b2d9472802c558c725faf333fbc1e3af7370';
 const fetchSource=name=>execFileSync('git',['-C',root,'show',pin+':'+base+name.split('/').at(-1)],{encoding:'utf8'});
 return createTranslatedChecker(G,rows,fetchSource,b=>createHash('sha256').update(b).digest('hex'));
}
if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
 const [receipt]=process.argv.slice(2);if(!receipt)throw Error('usage: node check-translated-1352.mjs RECORDED_BATCH');
 const packet=JSON.parse(readFileSync(receipt,'utf8')),G=loadEnvironment(),check=getTranslatedRunner(G);
 for(const [id,saved] of packet.rows){if(!G.nativeIds[19].includes(id))throw Error('unknown native row');const calculated=check(['7:1352','19:'+id]);if(JSON.stringify(calculated)!==JSON.stringify(saved))throw Error('replay mismatch '+id);}
 console.log(JSON.stringify({tested:packet.rows.length,rejected:packet.rows.filter(x=>x[1].proof).length}));
}
