'use strict';
function reconcile(panels,table,stock,fast){const fac=[1n];for(let i=1;i<=48;i++)fac.push(fac[i-1]*BigInt(i));const rows=[];for(let n=33;n<=47;n++){const v=panels[n],T=table.find(x=>x.n===n).finalThreshold,d=v.firstImmediatelyStrict;if(v.n!==n||T!==v.analyticThreshold||d*(d-1)<T||(d-1)*(d-2)>=T)throw Error('incorrect reflection cutoff');const band=fac[n-2],total=fac[n-1],rs=[],used=new Set;let strict=band*BigInt(n-d),openInPackets=0n;for(const{p,r}of v.packets){if(p.n!==n||r.n!==n||p.first!==r.first||p.first>=d||p.first<=1||p.fixedPrefix||used.has(p.first)||r.identity!=='0')throw Error('packet scope or overlap');used.add(p.first);if(stock&&JSON.stringify(stock.check(p))!==JSON.stringify(r))throw Error('original mismatch');if(fast&&JSON.stringify(fast.check(p))!==JSON.stringify(r))throw Error('second implementation mismatch');const names=new Set(),prefixWeights=p.open.reduce((s,z)=>{const key=z.join(',');if(z[0]!==p.first||z.some((x,i)=>!Number.isInteger(x)||x<1||x>=n||z.indexOf(x)!==i)||names.has(key))throw Error('invalid leaf');names.add(key);return s+fac[n-1-z.length]},0n);if(BigInt(r.strict)+BigInt(r.open)!==band||prefixWeights!==BigInt(r.open)||r.leaves!==p.cuts.length+p.open.length)throw Error('coverage totals');strict+=BigInt(r.strict);openInPackets+=prefixWeights;rs.push({first:r.first,leaves:r.leaves,references:r.references,openPrefixes:p.open.length,strict:r.strict,open:r.open});}const untouched=Array.from({length:d-1},(_,i)=>i+1).filter(i=>!used.has(i));if(total!==strict+openInPackets+BigInt(untouched.length)*band)throw Error('universe split');rows.push({order:n,reflectionThreshold:T,firstStrictByEnergy:d,strictByEnergyFirstLabels:n-d,profilePackets:rs,untouchedFirstLabels:untouched,strict:String(strict),unresolved:String(total-strict),permutations:String(total)});}return rows}
module.exports = {reconcile};
if(require.main === module){
 const path = require('node:path'), fs = require('node:fs');
 const assert = require('node:assert/strict');
 const src = path.join(__dirname,'../order32/full-and-inner-frontier');
 const pinned = require(path.join(src,'stock-inputs.json'));
 const table = JSON.parse(pinned['reflection-scale-panel.json']);
 const rows = {};
 for(let n=33;n<=47;n++) rows[n]=require('./n'+n+'.json');
 const full=process.argv.includes('--full');
 const loader=require(path.join(src,'loader.js'));
 const normal=full ? loader(pinned) : undefined;
 const fast=full ? loader({...pinned,'four-block-certificate.js':fs.readFileSync(path.join(src,'candidate-common-denominator.js'),'utf8')}) : undefined;
 const r = reconcile(rows,table,normal,fast);
 assert.deepEqual(r,require('./frontier.json'));
 console.log(JSON.stringify(r));
}
