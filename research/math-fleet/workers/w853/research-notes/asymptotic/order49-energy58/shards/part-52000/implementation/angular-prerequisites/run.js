'use strict';
const fs = require('node:fs');
const path = require('node:path');
const own = name => path.join(__dirname, name);
const get = name => fs.readFileSync(fs.existsSync(own(name)) ? own(name) : own('base/' + name), 'utf8');
const moduleOf = source => { const m = {exports:{}}; new Function('module', source)(m); return m.exports; };
const levels = Array.from({length:17}, (_,j)=>66+2*j);
function verify(read, chosen=levels, full=false) {
 if(full) moduleOf(read('graph/kernel/inputs/verify-inputs.js')).verify(name=>read('graph/kernel/inputs/'+name));
 const out = [];
 for (const L of chosen) {
  if (!levels.includes(L)) throw Error('unsupported order-49 energy ' + L);
  const mode = L < 70 ? 'subdivision' : L < 80 ? 'marks' : 'linked';
  const fresh = moduleOf(read(mode+'-direct.js')).direct(read,L);
  if (JSON.stringify(fresh)!==JSON.stringify(JSON.parse(read('receipts/'+L+'.json')))) throw Error('receipt mismatch at '+L);
  if (fresh.n!==49||fresh.L!==L||fresh.goal!=='1193333115437'||fresh.missing.length||!fresh.cells.length||fresh.cells.some(c=>c[4]!==true)||BigInt(fresh.lower)*100000n<=BigInt(fresh.goal)) throw Error('coverage failure at '+L);
  out.push({L,method:mode,cells:fresh.cells.length,lower:fresh.lower,goal:fresh.goal});
 }
 return out;
}
module.exports={levels,verify};
if (require.main===module) {const args=process.argv.slice(2),chosen=args.filter(s=>s!=='--full-inputs').map(Number);console.log(JSON.stringify(verify(get,chosen.length?chosen:levels,args.includes('--full-inputs')),null,2));}
