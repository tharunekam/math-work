'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),zlib=require('node:zlib');
const digest=b=>crypto.createHash('sha256').update(b).digest('hex');
const code=fs.readFileSync(path.join(__dirname,'transfer.cjs'),'utf8');
const [closures,getRoster]=new Function(code.slice(code.indexOf('function closures'), code.indexOf('const [f,d,g]'))+';return [closures,getRoster]')();
const orig=fs.readFileSync(process.argv[2]),ro=zlib.gunzipSync(fs.readFileSync(process.argv[3]));
if(digest(orig)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'||digest(ro)!=='3f15604b434f2ebb3e668e20292d4850ea36c57a13d99a1498794e77bd17741a')throw Error('identities');
const decode=b=>b.toString().trimEnd().split('\n').slice(1).map(l=>l.split(/\s+/).map(Number).slice(0,-1));
const F=decode(orig),roster=getRoster(JSON.parse(ro));const buf=fs.readFileSync(process.argv[4]);const cuts=decode(buf);
const old=closures(F,[],roster.map(x=>x.guard)),plus=closures(F,cuts,roster.map(x=>x.guard));
const candidates=[],roots=[];
for(let i=0;i<roster.length;i++){
 if(!plus[i])continue;
 const fixed=new Set(plus[i]),vs=new Set();for(const row of cuts){if(row.some(v=>fixed.has(v)))continue;const missing=row.filter(v=>!fixed.has(-v));if(missing.length>3||missing.length<2)continue;for(const l of missing)vs.add(Math.abs(l))}
 for(const v of vs){const p=roster[i];candidates.push([...p.guard,v],[...p.guard,-v]);roots.push([i,v]);}
}
const base=closures(F,[],candidates),extra=closures(F,cuts,candidates);
const gain=[],already=[],halves=[],newUnits=[];
for(let t=0;t<roots.length;t++){let [i,v]=roots[t];const j=t*2,oldClosed=base[j]===null&&base[j+1]===null,nowClosed=extra[j]===null&&extra[j+1]===null;const meta={family:roster[i].kind,index:roster[i].index,pivot:v};if(nowClosed&&oldClosed)already.push(meta);if(nowClosed&&!oldClosed)gain.push(meta);
 for(let k=0;k<2;k++)if(base[j+k]!==null && extra[j+k]===null) halves.push({...meta,sign:k===0?1:-1});}
const doc={original:digest(orig),roster:digest(ro),cuts_sha256:digest(buf),cut_count:cuts.length,unresolved_before:plus.filter(x=>x!==null).length,distinct_guard_candidates:new Set(roots.map(x=>x[0])).size,pivot_pairs_examined:roots.length,already_both:already,marginal_both:gain,marginal_children:halves};
fs.writeFileSync(process.argv[5],JSON.stringify(doc,null,2)+'\n');console.log('paired evaluations',roots.length,'distinct',doc.distinct_guard_candidates,'existing both',already.length,'new both',gain.length,'extra halves',halves.length,'new guard keys',Array.from(new Set(gain.map(e=>e.family+'-'+e.index))).join(','))
