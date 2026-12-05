#!/usr/bin/env node
// Arguments are the original DIMACS file, a projected row-family file and w02-frontier.json.gz.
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

const [formula,roster,out]=process.argv.slice(2);
const a=fs.readFileSync(formula),h=zlib.gunzipSync(fs.readFileSync(roster));
if(sha(a)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'||sha(h)!=='3f15604b434f2ebb3e668e20292d4850ea36c57a13d99a1498794e77bd17741a')throw Error('Input provenance');
const original=a.toString().trimEnd().split('\n').slice(1).map(x=>x.trim().split(/\s+/).map(Number).slice(0,-1)),cases=getRoster(JSON.parse(h));
const known=closures(original,[],cases.map(x=>x.guard));
if(known.filter(q=>q===null).length!==485)throw Error('Closure baseline');
const opens=known.map((r,i)=>r===null?null:[i,new Set(r)]).filter(x=>x!==null);
const rows=new Map();
for(let lo=1;lo<=182;lo++)for(const reverse of [false,true]){
 const cells=[0,4,25,38,39,64,83,96].map(x=>lo+(reverse?96-x:x)).sort((x,y)=>x-y);
 for(let mask=0;mask<256;mask++){
  const row=cells.filter((_,k)=>mask>>k&1);
  if(row.length<5||row.length>8)continue;
  const id=row.join(','); if(rows.has(id))continue;
  const conflicts=[],units={};
  for(const [i,ks] of opens){
   let u=0,c=0;
   for(const v of row){
     if(ks.has(-v)){c=2;break;}
     if(!ks.has(v)){u=v;if(++c>1)break;}
   }
   if(c===0)conflicts.push(i);
   if(c===1)units[i]=-u;
  }
  if(conflicts.length||Object.keys(units).length)rows.set(id,{row,conflicts,units,offset:lo,reversed:reverse,mask});
 }
}
const ordered=[...rows.values()].sort((u,v)=>v.row.length-u.row.length || v.conflicts.length-u.conflicts.length || Object.keys(v.units).length-Object.keys(u.units).length);
const output={original_sha256:sha(a),roster_sha256:sha(h),baseline:485,target_shape:[0,4,25,38,39,64,83,96],candidates:ordered,guard_order:cases.map(c=>[c.kind,c.index])};
fs.writeFileSync(out,JSON.stringify(output)+'\n');
for(const n of [8,7,6,5]){
 const z=ordered.filter(r=>r.row.length===n);
 console.log(n,z.length,JSON.stringify(z.slice(0,3).map(r=>[r.row,r.conflicts.length,Object.keys(r.units).length])));
}
