'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib'),cp=require('node:child_process');
const K=require('./ordinary-core.js');
const dir=process.argv[2]||'.',oid='0f77fd00f2ea3016a58c6b03f70e7f0fc2aa1abe';
const packed=zlib.gunzipSync(cp.execFileSync('git',['-C',dir,'cat-file','blob',oid],{maxBuffer:8000000}));
assert.equal(packed.length,67060);const words=[];for(let i=0;i<958;i++){let w='';for(const b of packed.subarray(70*i,70*i+70))for(let k=0;k<8;k++)w+=b>>k&1;assert.equal(w.replaceAll('0','').length,335);words.push(w);}
function runner(words,c,K,hered,opt={}){let stat={bases:words.length,cases:0,coarse:0,coverNodes:0,coverLeaves:0,timeouts:0,candidates:0,colNodes:0,colLeaves:0,nnNodes:0},res=[];for(const [id,word]of words){const m=K.markModel(16,word);for(const ix of c?c.get(id)||[]:Array.from({length:m.triples.length},(_,i)=>i)){const f=K.flagModel(m,m.triples[ix]);stat.cases++;if(f.cap+(hered?1:0)<0||f.delta.some(x=>x<0))continue;stat.coarse++;
  const terminal=opt.colour?(F,B)=>{const z=K.colour(F,B,hered,opt.colourLimit||100000);stat.colNodes+=z.nodes;if(z.timeout){stat.timeouts++;return true;}if(z.accept){stat.colLeaves++;return true;}return false;}:null;
  const z=K.checkCover(f,{hered,level:opt.level||2,terminal,limit:opt.limit||100000});stat.coverNodes+=z.nodes;stat.coverLeaves+=z.leaves;
  if(z.timeout)stat.timeouts++;if(z.feasible||z.timeout){res.push([id,ix,z.B||null]);stat.candidates++;}}
 }return {stat,res};}
function primary(hered){return runner(words.map((w,i)=>[i,w]),null,K,hered,{limit:300000});}
const direct=primary(false),hereditary=primary(true);
const stats={cases:0,coverNodes:0,colNodes:0,satNodes:0,colCalls:0,satCalls:0,timeout:0,pass:0};
let last=-1,m;const rows=[];
for(const [id,ix]of hereditary.res){if(id!==last){last=id;m=K.markModel(16,words[id]);}const F=K.flagModel(m,m.triples[ix]);let count=0,bad=false,pass=false;const z=K.checkCover(F,{hered:true,level:2,limit:400000,terminal:(F,B)=>{stats.colCalls++;const x=K.colouredSpokes(F,B,true,100000,(M,st,h)=>{stats.satCalls++;const w=K.colourNN(M,st,h,50000);stats.satNodes+=w.nodes;return w;});count+=x.nodes;if(x.timeout){bad=true;return true;}if(x.accept){pass=true;return true;}return false;}});
const timeout=bad||z.timeout;stats.cases++;stats.coverNodes+=z.nodes;stats.colNodes+=count;stats.timeout+=Number(timeout);stats.pass+=Number(pass);rows.push([id,ix,z.nodes,count,timeout,pass]);}
const actual={input:oid,uncoloured:{direct:direct.stat,hereditary:hereditary.stat},coloured:stats};const json=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),'utf8'));assert.deepEqual(actual,json('receipt-335.json'));assert.deepEqual(rows,json('per-flag-335.json'));
assert.equal(stats.timeout+stats.pass,0);console.log(JSON.stringify(actual));
