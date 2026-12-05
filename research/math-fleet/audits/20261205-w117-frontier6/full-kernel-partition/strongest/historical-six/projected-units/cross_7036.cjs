'use strict';
const {readFileSync,writeFileSync}=require('node:fs'),{gunzipSync}=require('node:zlib'),{createHash}=require('node:crypto'),{join}=require('node:path');
function closures(original,additional,cubes) {
 const rows=[...original,...additional],OFFSET=278,ws=Array.from({length:557},()=>[]),idx=[],vals=new Int8Array(279),trail=[];let head=0;
 function value(l){return (l<0?-1:1)*vals[Math.abs(l)]}
 function put(l){const q=value(l);if(q)return q>0;trail.push(l);vals[Math.abs(l)]=l<0?-1:1;return true}
 function reset(m){while(trail.length>m)vals[Math.abs(trail.pop())]=0;head=m}
 for(let i=0;i<rows.length;i++){const r=rows[i];idx.push([0,1]);if(r.length===1){if(!put(r[0]))throw Error('base clash')}else{ws[OFFSET+r[0]].push(i);ws[OFFSET+r[1]].push(i)}}
 function bcp(){while(head<trail.length){const l=-trail[head++],watchers=ws[l+OFFSET];let j=0;
 while(j<watchers.length){const id=watchers[j],c=rows[id],w=idx[id],wi=c[w[0]]===l?0:1;
 if(c[w[wi]]!==l)throw Error('broken watch');const other=w[wi^1],o=c[other];if(value(o)>0){j++;continue}
 let move=-1;for(let t=0;t<c.length;t++){if(t!==other&&value(c[t])>=0){move=t;break}}
 if(move>=0){w[wi]=move;watchers[j]=watchers[watchers.length-1];watchers.pop();ws[OFFSET+c[move]].push(id)}
 else{if(!put(o))return id+1;j++}}}return 0}
if(bcp())throw Error('global root already conflicts');const start=trail.length,answer=[];for(const g of cubes){let ok=true;for(const v of g)if(!put(v))ok=false;const conflict=ok?bcp():-1;answer.push(conflict===0?trail.slice().sort((a,b)=>Math.abs(a)-Math.abs(b)):null);reset(start)}return answer}

const sha=b=>createHash('sha256').update(b).digest('hex');
const assert=(s,m='invalid source')=>{if(!s)throw Error(m)};
function rows(path){let b=readFileSync(path);if(path.endsWith('.gz'))b=gunzipSync(b);const lines=b.toString('ascii').trim().split(/\n/).map(s=>s.trim()).filter(x=>x&&!x.startsWith('c'));const hdr=lines.shift().split(/\s+/);assert(hdr[0]==='p'&&hdr[1]==='cnf'&&Number(hdr[2])===278&&Number(hdr[3])===lines.length,path);return {rows:lines.map(s=>{const a=s.split(/\s+/).map(Number);assert(a.pop()===0&&a.every(l=>l&&Math.abs(l)<=278));return a}),bytes:b.length,sha256:sha(b)}}
const [d,root,ap44,archive7036,affine5275,output]=process.argv.slice(2);
const original=rows(join(root,'input/inputs/formula.cnf')),prior=rows(join(d,'3829-base.cnf')),eleven=rows(join(d,'../first-five-plus.cnf')),affine=rows(affine5275),ap=rows(ap44),combined=rows(archive7036);
assert(original.sha256==='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'&&original.rows.length===21602);
assert(prior.rows.length===3829&&eleven.rows.length===11&&affine.rows.length===5275&&combined.rows.length===7036&&ap.rows.length===44);
assert(combined.sha256==='8ea65d6e4368225f8a3719846352b62a18bb8adb800780e68aa4cc8a986eb34f');
assert(ap.sha256==='771168008527c12893c7b71b8481bfe7f1e48400afadda3b99dbb5d2a2377d4e');
const small=JSON.parse(readFileSync(join(d,'seventeen-global-rup.json')));assert(small.steps.length===1118);
const g=JSON.parse(readFileSync(join(d,'../w117-canonical-guard-order.json')));assert(g.length===2191);
const key=c=>c.slice().sort((a,b)=>a-b).join(',');
const unique=cc=>[...new Map(cc.map(c=>[key(c),c])).values()];
const old=[[...eleven.rows,[-191,-198,-217,-234,-249],[-187,-202,-219,-238,-245]]].flat();
const basis=unique([...prior.rows,...old,...small.steps.map(s=>s[0])]);
const a=closures(original.rows,basis,g);assert(a.filter(v=>v===null).length===559);
const tests={'5275-original-RUP':affine.rows,'44-geometric':ap.rows,'5275-and-44':[...affine.rows,...ap.rows],'7036-archive-with-original-1760-catalogue':combined.rows,'7036-and-44':[...combined.rows,...ap.rows]};
const out={original:original.sha256,inputs:{main_and_2994:prior.sha256,eleven:eleven.sha256,affine5275:affine.sha256,combined7036:combined.sha256,ap44:ap.sha256,canonical_guards:sha(readFileSync(join(d,'../w117-canonical-guard-order.json'))),standalone_17:sha(readFileSync(join(d,'seventeen-global-rup.json')))},basis_unique:basis.length,source_guards:g.length,baseline_closed:559,tests:{}};
for(const [n,added] of Object.entries(tests)){
 const union=unique([...basis,...added]),r=closures(original.rows,union,g);const closed=[],units=[];
 for(let i=0;i<g.length;i++){if(a[i]===null){assert(r[i]===null);continue}if(r[i]===null){closed.push(i);continue}assert(a[i].every(l=>r[i].includes(l)));const plus=r[i].filter(l=>!a[i].includes(l));if(plus.length)units.push({id:i,known_before:a[i].length,additional_literals:plus});}
 out.tests[n]={all_closed:r.filter(x=>x===null).length,additional_closed:closed,additional_units:units,total_number_of_extra_units:units.reduce((a,b)=>a+b.additional_literals.length,0),unique_supplements:union.length-basis.length};
}
writeFileSync(output,JSON.stringify(out,null,2)+'\n');console.log(Object.fromEntries(Object.entries(out.tests).map(([k,v])=>[k,[v.all_closed,v.additional_closed,v.total_number_of_extra_units]])));
