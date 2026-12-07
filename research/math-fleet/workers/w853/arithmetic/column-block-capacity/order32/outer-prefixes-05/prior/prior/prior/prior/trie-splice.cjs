"use strict";
const fs=require("node:fs"),zlib=require("node:zlib"),assert=require("node:assert/strict");
const {lowCounter}=require("./core/low-counter"),{countEnergies}=require("./core/energy-histogram");
const spec=require("./manifest.json"),old=require("./original-frontier.json"),base=old.factorialFrontier,rows=require("./endpoints37/rescues.json");
const originalOpen=base.missing.slice();for(const fn of ["base-123.b64","base-213.b64"]){const z=JSON.parse(zlib.gunzipSync(Buffer.from(fs.readFileSync(__dirname+"/endpoints37/"+fn,"utf8"),"base64")));originalOpen.push(...z.p.open);}
const n=32,N=31,cap=184,c=lowCounter(n,cap),fac=[1n];for(let i=1;i<=N;i++)fac[i]=BigInt(i)*fac[i-1];
const contains=(p,q)=>p.length<=q.length&&p.every((x,i)=>q[i]===x);
function disjoint(list){const root={};for(const p of list){let z=root;assert.equal(new Set(p).size,p.length);for(const d of p){assert(Number.isInteger(d)&&d>0&&d<=N&&!z.end);z=z[d]||(z[d]={});}assert.equal(Object.keys(z).length,0);z.end=true;}}
function subtract(open,cut){const after=[];for(const p of open){if(contains(cut,p))continue;if(!contains(p,cut)){after.push(p);continue;}let w=p;for(let j=p.length;j<cut.length;j++){const v=cut[j];for(let d=1;d<=N;d++)if(d!==v&&!w.includes(d))after.push(w.concat(d));w=w.concat(v);}}return after;}
function low(open,budget=184){return open.reduce((s,p)=>s+c.prefix(p,budget),0n);}
disjoint(originalOpen);assert.equal(String(low(originalOpen)),old.lowFrontier.unresolvedLow);
let open=originalOpen;for(const p of [[6,1],[1,3],[3,1]])open=subtract(open,p);
assert.equal(String(low(open)),"772477219306160466");
const shellData=require("./energy-four/records.json"),shellWords=[[3],[4],[5],[6],...shellData.map(x=>x.pair)].map(ds=>{const w=Array.from({length:31},(_,i)=>i+1);for(const d of ds)[w[d-1],w[d]]=[w[d],w[d-1]];return w;});
const changes=[];for(const p of spec.rows.map(x=>x.prefix).concat(rows.map(x=>x.prefix),spec.cylinders,shellWords)){const before=low(open);open=subtract(open,p);changes.push({prefix:p,additionalStrictLow:String(before-low(open))});}
disjoint(open);const grouped=new Map();for(const p of open){const k=p.length;if(!grouped.has(k))grouped.set(k,[]);grouped.get(k).push(p);}
const forward=Array(93).fill(0n);for(const group of grouped.values()){const t=countEnergies(n,cap,group);t.counts.forEach((x,i)=>forward[i]+=BigInt(x));}
let cumulative=0n;for(let i=0;i<93;i++){cumulative+=forward[i];assert.equal(cumulative,low(open,2*i));}
const remain=low(open),total=1024748670143007842n;console.log(JSON.stringify({n,cap,openLeaves:open.length,changed:changes,unresolvedCoefficients:forward.map(String),unresolvedLow:String(remain),lowStrict:String(total-remain-1n),identity:"1",allStrict:String(fac[N]-remain-1n)}));