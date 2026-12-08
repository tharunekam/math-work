'use strict';
const {pg,pd,pm,pp,mon,modp}=require('./six-higher-eight-pin-curve-sieve.js');
const {splitWords}=require('./six-higher-model-one-concurrent-steps.js');
const {isolates}=require('./six-higher-model-nine-real-census.js');
const prime=65521n;
function modularFactors(raw){const trim=p=>{while(p.length&&!p.at(-1))p.pop();return p;},P=mon(trim(raw.map(z=>modp(Number(BigInt(z)%prime)))));if(P.length!==raw.length)return null;
 const X=[0,1],rem=(a,b)=>pd(a,b)[1],pow=(a,e,p)=>{let v=[1];a=rem(a,p);while(e){if(e&1n)v=rem(pm(v,a),p);e>>=1n;if(e)a=rem(pm(a,a),p);}return v;},out=[];
 function equal(p,k){p=mon(p);if(p.length-1===k){out.push(p.join());return;}const e=(prime**BigInt(k)-1n)/2n;
 for(let n=1n;;n++){let t=n,seed=[];while(t){seed.push(Number(t%prime));t/=prime;}if(seed.length===1){if(n===1n)n=prime-1n;continue;}const g=pg(p,pp(pow(seed,e,p),[1],-1));if(g.length>1&&g.length<p.length){equal(g,k);equal(trim(pd(p,g)[0]),k);return;}}}
 let p=mon(trim(pd(P,pg(P,trim(P.slice(1).map((a,i)=>modp(a*(i+1))))))[0])),h=X;for(let k=1;2*k<=p.length-1;k++){h=pow(h,prime,p);const g=pg(p,pp(h,X,-1));if(g.length>1){equal(g,k);p=mon(trim(pd(p,g)[0]));if(p.length>1)h=rem(h,p);}}
 if(p.length>1)out.push(p.join());return out;}
function sevenSupports(rows,threshold=8){const wild=new Set(rows.filter(t=>t.wild).map(t=>t.id)),polys=new Map(),roots=new Map();for(const row of rows)for(const p of row.cosinePolynomials||[]){const k=p.join();if(!polys.has(k))polys.set(k,{p,ids:new Set()});polys.get(k).ids.add(row.id);}
 for(const info of polys.values()){info.mods=modularFactors(info.p);if(info.mods===null){for(const i of info.ids)wild.add(i);continue;}for(const r of info.mods){if(!roots.has(r))roots.set(r,new Set());for(const i of info.ids)roots.get(r).add(i);}}
 if(wild.size>=threshold)throw Error('generic wild records exceed threshold');const retained=new Map();for(const entry of polys.values()){if(!(entry.mods||[]).some(m=>new Set([...wild,...roots.get(m)]).size>=threshold))continue;for(const id of entry.ids){if(!retained.has(id))retained.set(id,[]);retained.get(id).push(entry.p);}}
 const parts=splitWords([...retained].map(([id,cosinePolynomials])=>({word:[id],cosinePolynomials})));const supports=[];for(const t of parts){const ids=[...new Set([...wild,...t.words.map(w=>w[0])])].sort((a,b)=>a-b);if(ids.length<threshold)continue;const realRoots=isolates(t.poly.map(BigInt)).map(r=>r.map(String));if(realRoots.length)supports.push({poly:t.poly,recordIds:ids,realRoots});}return {input:rows.length,threshold,wild:[...wild],distinctPolynomials:polys.size,modularAtoms:roots.size,survivingRecords:retained.size,survivingRecordsTimesPolynomials:[...retained.values()].reduce((s,p)=>s+p.length,0),supports};}
module.exports={modularFactors,sevenSupports};
if(require.main===module){const id=Number(process.argv[2]);let rows=[];for(let j=0;j<1848;j+=24)rows.push(...require('./five-circular-seven-ap-'+id+'/records-'+String(j).padStart(4,'0')+'.json'));console.log(JSON.stringify(sevenSupports(rows)));}