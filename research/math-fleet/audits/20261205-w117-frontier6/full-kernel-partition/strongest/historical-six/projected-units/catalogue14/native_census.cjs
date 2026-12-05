const fs=require('fs'),crypto=require('crypto'),path=require('path'),zlib=require('zlib');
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
const read=p=>p.endsWith('.gz')?zlib.gunzipSync(fs.readFileSync(p)).toString():fs.readFileSync(p,'utf8');
const parse=(p,kind)=>read(p).trim().split('\n').filter(s=>s.trim()&&!s.startsWith('p ')).map(s=>{const a=s.trim().split(/\s+/).map(Number),k=a.indexOf(0);if(k<0)throw Error('no separator');return a.slice(0,k);});
const [original,oldRows,outerPath,guardPath,baseTape,extraTape,outPath]=process.argv.slice(2);const orig=parse(original),old=parse(oldRows),fixed=JSON.parse(read(outerPath)),guards=JSON.parse(read(guardPath)),one=parse(baseTape),two=parse(extraTape);if(orig.length!==21602||old.length!==3829||guards.length!==2191)throw Error('inputs');const before=closures(orig,[...old,...fixed,...one],guards),after=closures(orig,[...old,...fixed,...one,...two],guards),alone=closures(orig,[...one,...two],guards);const delta={prior:before.filter(x=>!x).length,current:after.filter(x=>!x).length,pure_source_only:alone.filter(x=>!x).length,added:after.flatMap((x,i)=>!x&&before[i]?[i]:[]),units:after.flatMap((x,i)=>{if(!x||!before[i])return [];const more=x.filter(v=>!before[i].includes(v));return more.length?[[i,more]]:[]})};delta.pure_terminal=delta.added.filter(i=>!alone[i]);delta.pure_units=delta.units.filter(([i,q])=>!alone[i]||q.every(v=>alone[i].includes(v)));fs.writeFileSync(outPath,JSON.stringify(delta,null,2)+'\n');console.log(JSON.stringify(delta));
