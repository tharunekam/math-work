"use strict";
const assert=require("node:assert/strict");
function tally(roots,rows,counter,countEnergies,old,atoms=[]){
 const n=32,cap=184,C=counter(n,cap),num=p=>C.prefix(p,cap),key=p=>p.join(),active=new Map();
 for(const [p,c] of roots){assert.equal(p.length,2);assert.equal(C.prefix(p,4),0n);assert.equal(String(num(p)),c);assert(!active.has(key(p)));active.set(key(p),p);}
 assert.equal([...active.values()].reduce((s,p)=>s+num(p),0n),BigInt(old.lowOpen));
 const starts=[],returned=[],visits=[];
 function remove(p){let ancestor;for(let i=p.length;i>=2;i--){const u=p.slice(0,i);if(active.has(key(u))){ancestor=u;break;}}assert(ancestor,"new packet must lie inside a genuine open cylinder");
 active.delete(key(ancestor));let u=ancestor;for(let i=ancestor.length;i<p.length;i++){for(let d=1;d<n;d++)if(d!==p[i]&&!u.includes(d)){const q=u.concat(d);if(num(q)>0n)active.set(key(q),q);}u=u.concat(p[i]);}}
 for(const row of rows){const p=row.prefix;remove(p);starts.push(p);let left=0n;for(const u of row.unresolved){assert(u.length>=p.length&&p.every((d,i)=>d===u[i]));const count=num(u);if(count){assert(!active.has(key(u)));active.set(key(u),u);returned.push(u);left+=count;}}
  const gain=num(p)-left;assert(gain>=0n);visits.push({prefix:p,low:String(num(p)),left:String(left),gain:String(gain)});}
 function bins(list){const h=Array(93).fill(0n);for(let i=1;i<=31;i++){const ps=list.filter(p=>p.length===i);if(!ps.length)continue;let z=countEnergies(n,cap,ps);z.counts.forEach((x,k)=>h[k]+=BigInt(x));}return h;}
 for(const p of atoms){assert.equal(p.length,31);assert.equal(num(p),1n);let present=false;for(let i=2;i<=31;i++)if(active.has(key(p.slice(0,i)))){present=true;break;}if(present){remove(p);starts.push(p);visits.push({prefix:p,low:"1",left:"0",gain:"1",source:"exact-E6"});}}
 const A=bins(starts),B=bins(returned),remaining=[...active.values()],after=bins(remaining);
 const predicted=old.byEnergyOpen.map((x,k)=>BigInt(x)-A[k]+B[k]);assert.deepEqual(after,predicted);
 const open=after.reduce((s,x)=>s+x,0n),gain=visits.reduce((s,x)=>s+BigInt(x.gain),0n);
 assert.equal(open,BigInt(old.lowOpen)-gain);assert.equal(open,remaining.reduce((s,p)=>s+num(p),0n));
 let total=1n;for(let j=2;j<=31;j++)total*=BigInt(j);const strict=BigInt(old.allStrict)+gain;assert.equal(strict+open+1n,total);
 const pairs=roots.map(([p])=>{const left=remaining.filter(u=>p.every((d,i)=>d===u[i])).reduce((s,u)=>s+num(u),0n);return {prefix:p,open:String(left)};});
 return {n,packets:rows.length,pairs,extraStrict:String(gain),lowStrict:String(BigInt(old.lowStrict)+gain),allStrict:String(strict),lowOpen:String(open),identity:"1",remaining,byEnergyOpen:after.map(String),visits};
}
module.exports={tally};