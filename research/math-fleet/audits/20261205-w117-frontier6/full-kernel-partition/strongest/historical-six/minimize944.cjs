'use strict';
const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path');
const source=fs.readFileSync(path.join(__dirname,'transfer.cjs'),'utf8');
const closures=new Function(source.slice(source.indexOf('function closures'),source.indexOf('function getRoster'))+'\n return closures;')();
const rows=fs.readFileSync(process.argv[2]);const digest=b=>crypto.createHash('sha256').update(b).digest('hex');
if(digest(rows)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729')throw Error('wrong original');
const clauses=rows.toString().trimEnd().split('\n').slice(1).map(l=>l.split(/\s+/).map(Number).slice(0,-1));
const info=JSON.parse(fs.readFileSync(path.join(__dirname,'ablation-3.json'))), guard=info.newly_closed[0].guard;
const six=JSON.parse(fs.readFileSync(path.join(__dirname,'../hitting/six-direct/3.json'))).guard;
const cut=six.map(x=>-x);let st=123456789;
function rand(){ st^=st<<13;st^=st>>>17;st^=st<<5;return st>>>0 }
const copies=Array.from({length:96},(_,j)=>{const perm=guard.slice();if(j>0)for(let i=perm.length-1;i>0;i--){const p=rand()%(i+1);[perm[i],perm[p]]=[perm[p],perm[i]]}return {guard:guard.slice(),order:perm}});
for(let i=0;i<guard.length;i++){
 const inputs=copies.map(c=>c.guard.filter(x=>x!==c.order[i]));
 const out=closures(clauses,[cut],inputs);
 for(let k=0;k<copies.length;k++)if(out[k]===null)copies[k].guard=inputs[k];
}
const distinct=[...new Map(copies.map(c=>[c.guard.join(','),c.guard])).values()].sort((a,b)=>a.length-b.length||a.join(',').localeCompare(b.join(',')));
const without=closures(clauses,[],distinct);if(without.some(x=>x===null))throw Error('already RUP');
const minus=distinct.flatMap(g=>g.map(x=>g.filter(y=>y!==x)));if(closures(clauses,[cut],minus).some(x=>x===null))throw Error('not irreducible');
const doc={seed:123456789,permutations:copies.length,guard,learned_global_six:cut,source_sha256:digest(rows),distinct_minimal_guards:distinct,all_single_deletions_consistent:minus.length,smallest:distinct[0]};
fs.writeFileSync(path.join(__dirname,'minimal944.json'),JSON.stringify(doc,null,2)+'\n');console.log(distinct.length,distinct[0].length,JSON.stringify(distinct[0]),minus.length);
