'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),path=require('node:path');
const here=s=>path.join(__dirname,s),raw=fs.readFileSync(here('ordinary-core.js'),'utf8');
function physicalFlag(w,superW=null){const [a,b]=w.pair,n=w.n,pair=1<<a|1<<b,V=Array.from({length:n},(_,i)=>i).filter(i=>!(pair>>i&1)),H=new Set(w.edges),oldWord=[],O=[],N=[];for(let i=0;i<16;i++){if(H.has(pair|1<<V[i]))N.push(i);else O.push(i);}
 for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)for(let k=j+1;k<16;k++)oldWord.push(H.has(1<<V[i]|1<<V[j]|1<<V[k])?'1':'0');
 const rows=N.map(i=>O.reduce((s,z,k)=>{const p=1<<V[i]|1<<V[z];return s|((Number(H.has(p|1<<a))+2*Number(H.has(p|1<<b)))<<(2*k));},0));
 const B=rows.map(r=>[0,1,2].reduce((s,k)=>s|(Number((r>>(2*k)&3)!==3)<<k),0));
 return {O,N,B,rows,word:superW||oldWord.join('')};}
function atTarget(source,t){return source.replace(/q-331/g,`q-${14*t-6445}`).replace(/degree\[v\]-61/g,`degree[v]-${t-423}`).replace(/-147\+S/g,`-${1115-2*t}+S`).replace(/\b484\b/g,''+t).replace(/\b82\b/g,''+(t-402));}
const witness=JSON.parse(fs.readFileSync(here('physical-control.json'),'utf8')),family=new Set(witness.edges),p=witness.pair.reduce((s,x)=>s|1<<x,0);
assert.equal(family.size,483);assert.equal(witness.edges.filter(t=>(t&p)===p).length,13);
let checked=0;for(let a=0;a<18;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++){const v=[a,b,c,d],m=v.reduce((s,i)=>s|1<<i,0);assert(v.some(x=>!family.has(m^1<<x)));checked++;}assert.equal(checked,3060);
const x=physicalFlag(witness),source=raw.slice(0,raw.lastIndexOf('module.exports'));
const kernel=t=>Function(atTarget(source,t)+';return {markModel,flagModel,checkCover,colouredSpokes,colourNN}')();
const good=kernel(483),m=good.markModel(16,x.word);assert.equal(m.q,335);
const g=good.flagModel(m,x.O);const yes=good.colourNN(g,x.rows,false,100000);assert(yes.accept&&!yes.timeout);
const hard=kernel(484),f=hard.flagModel(m,x.O);let total=0,nn=0;
const no=hard.checkCover(f,{hered:true,level:2,limit:5000000,terminal:(M,B)=>{const co=hard.colouredSpokes(M,B,true,200000,(z,r,h)=>hard.colourNN(z,r,h,200000));total+=co.nodes;nn+=co.nnNodes||0;assert(!co.timeout);return co.accept;}});
assert(!no.feasible&&!no.timeout);const report={positive:{edges:family.size,codegree:13,quadruples:checked,q:m.q,outsiders:x.O,feasible:yes.accept,timeout:yes.timeout,nnNodes:yes.nodes},negative:{z:no,cn:total,sn:nn}};assert.deepEqual(report,JSON.parse(fs.readFileSync(here('control-receipt.json'),'utf8')));console.log(JSON.stringify(report));