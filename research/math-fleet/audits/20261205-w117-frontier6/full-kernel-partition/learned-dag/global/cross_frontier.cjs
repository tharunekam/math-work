#!/usr/bin/env node
// Arguments are the original DIMACS file, the globally discharged derived DIMACS database and w02-frontier.json.gz.
'use strict';
const fs=require('node:fs'), crypto=require('node:crypto'), zlib=require('node:zlib');
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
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
function getRoster(f){const groups=[['external28',f.initial_externally_exhausted],['external1098',f.complete_subcube_runs.map(x=>x.cube)],['pending53',f.pending]],root={};for(const [,gs] of groups)for(const g of gs){let at=root;for(const v of g){if(at.end||at.width&&at.width!==Math.abs(v))throw Error('prefix width');at.width=Math.abs(v);at=at[v]??={}}if(Object.keys(at).length)throw Error('double');at.end=true}const holes=[];function rec(t,p){if(t.end)return;for(const v of [t.width,-t.width]){if(t[v])rec(t[v],[...p,v]);else holes.push([...p,v])}}rec(root,[]);if(holes.length!==1012)throw Error('holes');groups.push(['omitted1012',holes]);const out=groups.flatMap(([kind,qs])=>qs.map((guard,i)=>({kind,index:i,guard})));if(out.length!==2191)throw Error('total');return out}
const [f,d,g]=process.argv.slice(2);const a=fs.readFileSync(f),b=zlib.gunzipSync(fs.readFileSync(d)),h=zlib.gunzipSync(fs.readFileSync(g));
if(sha(a)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'||sha(b)!=='50db7faa16d340c9992fcd61ad7004084e4af44fe87957f2f4ac3b51f465c617'||sha(h)!=='3f15604b434f2ebb3e668e20292d4850ea36c57a13d99a1498794e77bd17741a')throw Error('source identity');
const cnf=s=>s.toString('ascii').trimEnd().split('\n').slice(1).map(l=>l.trim().split(/\s+/).map(Number).slice(0,-1));
const original=cnf(a),cuts=cnf(b),cases=getRoster(JSON.parse(h));const old=closures(original,[],cases.map(x=>x.guard)),next=closures(original,cuts,cases.map(x=>x.guard));
const baseline={},newly_closed=[],extra_units=[];
for(const [i,c] of cases.entries()){
 const x=old[i],y=next[i];if(x===null){if(y!==null)throw Error('unsound transfer');baseline[c.kind]=(baseline[c.kind]??0)+1}
 else if(y===null)newly_closed.push(c);else{const added=y.filter(k=>!x.includes(k));if(x.some(k=>!y.includes(k)))throw Error('closure shrink');if(added.length)extra_units.push({family:c.kind,index:c.index,old_known:x.length,new_known:y.length,added})}}
if(Object.values(baseline).reduce((a,b)=>a+b,0)!==485)throw Error('baseline count');console.log(JSON.stringify({original_guards:cases.length,baseline,newly_closed,extra_units,total_extra_units:extra_units.reduce((v,g)=>v+g.added.length,0)},null,2));
