'use strict';
const assert=require('node:assert/strict'),F=require('./fixed-law'),E=require('./energy-order'),record=require('./record.json');
const n=45,P='818918829096516697815324218466956649233030524960331917517605226402885081847979202133974973164233344499580928',parts=record.inner.parts;
function inner(k,energy){const x=Array.from({length:n},(_,i)=>i),used=new Uint8Array(k+1),out=[];function go(i,r){if(i>k){if(r===0)out.push(x.slice());return;}for(let j=1;j<=k;j++)if(!used[j]&&(j-i)**2<=r){x[i]=j;used[j]=1;go(i+1,r-(j-i)**2);used[j]=0;}}go(1,energy);return out;}
function run(){const refs=record.inner.refs.map(a=>Array.from({length:n},(_,i)=>i<a.length?a[i]:i)),all=refs.map(f=>F.frozen(f,parts,P));
 for(const r of record.inner.reports){const ws=inner(r.k,r.L);assert.equal(ws.length,r.total);for(const w of ws)assert(all.some(k=>k.price(w).strict));}
 const calib=[];for(const r of record.calibration){const e=E.energyWords(n,r.L);assert.equal(String(e.N),r.domain);let passed=0;const missing=[];for(let j=0;j<512;j++){const ix=e.N*BigInt(2*j+1)/1024n,w=e.nth(ix);if(all.some(k=>k.price(w).strict))passed++;else missing.push(String(ix));}assert.equal(passed,r.strict);assert.deepEqual(missing,r.initial.map(z=>z[0]));calib.push([r.L,passed,512]);}
 console.log(JSON.stringify({n,inner:record.inner.reports.map(r=>[r.k,r.L,r.total]),calibration:calib}));}
if(require.main===module)run();module.exports={run};