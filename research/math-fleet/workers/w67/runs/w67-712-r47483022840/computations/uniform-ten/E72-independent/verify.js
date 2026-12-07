'use strict';
const fs=require('node:fs'),zlib=require('node:zlib'),path=require('node:path'),file=n=>path.join(__dirname,n),read=n=>fs.readFileSync(file(n));
function words(n){let s=read(n);if(n.endsWith('.gz'))s=zlib.gunzipSync(s);return s.toString('utf8').trim().split(/\s+/);}
const layer=Function(read('ordinary.js').toString()+'\nreturn W=>{const q=layer(W.map(w=>fromWord(9,w)),72,(n,e)=>maybe(n,e,4));return {nodes:q.nodes,labels:q.labels,accepted:q.accepted,words:q.roster.map(z=>toWord(10,z.edges))};};')();
const terminal=Function(read('rooted72-exact.js').toString()+'\nreturn allRooted10;')(),parents=[51,52,53,54].flatMap(n=>words('E9-'+n+'.txt')),found=new Set;
const totals={batches:0,nineParents:parents.length,nodes:0,labels:0,accepted:0,ordinary:0,orientations:0,degreeChoices:0,legal:0};
for(let b=0;b<parents.length;b+=125){const q=layer(parents.slice(b,b+125)),fresh=q.words.filter(w=>!found.has(w));for(const w of fresh)found.add(w);const z=terminal(fresh,72,0,fresh.length);totals.batches++;for(const k of ['nodes','labels','accepted'])totals[k]+=q[k];totals.ordinary+=fresh.length;for(const r of Object.values(z.stats)){totals.orientations+=r.rows;totals.degreeChoices+=r.degreeChoices;totals.legal+=r.legal;}
 if(process.argv.includes('--batches'))console.error(JSON.stringify({begin:b,nodes:q.nodes,labels:q.labels,accepted:q.accepted,fresh:fresh.length,stats:z.stats}));}
const target=words('E72-H4.txt.gz');if(JSON.stringify([...found].sort())!==JSON.stringify(target.sort())||JSON.stringify(totals)!==JSON.stringify(JSON.parse(read('receipt.json'))))throw Error('census mismatch');console.log(JSON.stringify(totals,null,2));
