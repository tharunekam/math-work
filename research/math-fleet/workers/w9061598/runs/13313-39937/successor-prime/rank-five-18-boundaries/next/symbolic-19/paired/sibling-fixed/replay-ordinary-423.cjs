"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const dir=__dirname,get=(base,file)=>JSON.parse(fs.readFileSync(path.join(base,file)));
const named=path.resolve(dir,"../../named-20"),p=path.resolve(dir,".."),root=path.resolve(dir,"../../../../..");
const rows=fs.readdirSync(named).filter(x=>/^profiles-.*\.json$/.test(x)).sort().flatMap(x=>get(named,x));
const names=new Set(["3","5","7","19","31","223","607",...rows.flatMap(x=>x.names)]),tips=new Set();
for(const x of rows){let t=[31n,223n,607n];for(const v of x.names){const q=BigInt(v);t=t.filter(u=>(q+1n)%u!==0n);t.push(q);}for(const q of t)tips.add(String(q));}
assert.equal(names.size,508);assert.equal(tips.size,491);
assert.ok(get(dir,"variable.json").lowPool.every(q=>names.has(q)));
assert.ok(get(dir,"coverage.json").distinctTips.every(q=>tips.has(q)));
const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x<0n?-x:x;};
for(const [name,n] of [["CS",30],["CQ",14]]){
 const lifts=fs.readdirSync(named).filter(x=>x.startsWith("lift-"+name+"-")).sort().flatMap(x=>get(named,x));
 assert.equal(lifts.length,n);for(const x of lifts){assert.equal(x.gcd,"1");assert.equal(gcd(C,name==="CS"?BigInt(x.result)-2n:BigInt(x.norm)),1n);}
}
for(const [a,count] of [[1,80],[3,81]]){
 const log=fs.readFileSync(path.join(root,"rank-six-reopened/sixteen/combined-one-symbol/crt-"+a+".txt"),"utf8");
 assert.ok(log.includes("survivors "+count+" hits 0"));
}
const gs=get(path.join(dir,"cofactor"),"completed.json"),all=fs.readdirSync(p).filter(x=>/^word-.*\.json$/.test(x)).sort().flatMap(x=>get(p,x));
assert.ok(all.every(x=>x.divisors.length===0&&x.fixedHits.length===0));
const sub=all.flatMap(x=>x.rows).filter(x=>x.kind==="sibling"&&Number(x.j2)%4===0);
const summary=get(dir,"ordinary-423.json");assert.equal(sub.length,summary.ordinaryIntervals);
assert.ok(sub.every(x=>gs.covered31.includes(+x.j)&&gs.covered31.includes(+x.j2)));
assert.ok(sub.every(x=>Number(x.firstK)>=summary.crtRange[0]&&Number(x.lastK)<=summary.crtRange[1]));
const forms=sub.flatMap(x=>x.forms);
assert.equal(forms.reduce((t,x)=>t+x.wordCongruences,0),summary.wordCongruences);
assert.equal(forms.reduce((t,x)=>t+x.exactDivisions,0),summary.wordExactDivisions);
assert.equal(Math.max(...sub.map(x=>x.cap)),summary.ordinaryMaximumValuation);
assert.ok(sub.every(x=>BigInt(x.j)*(13313n+39936n*BigInt(x.firstK))-1n>2n**56n));
console.log("423 ordinary sibling alternatives excluded at support 45, valuation at most 2849 versus 3329.");
