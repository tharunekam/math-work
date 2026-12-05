'use strict';
const fs = require('node:fs');
const crypto = require('node:crypto');
const sha = b => crypto.createHash('sha256').update(b).digest('hex');

function signedProducer(formula) {
const pos=formula.filter(r=>r.every(v=>v>0)).map(r=>r.map(x=>x-1)), M=pos.length,N=278,W=Math.ceil(M/32);
const incident=Array.from({length:N},()=>[]),pairs=Array.from({length:N},()=>[]),thirds=Array.from({length:N*N},()=>[]),units=[];
for(let i=0;i<M;i++)for(let v of pos[i])incident[v].push(i);
for(let r of formula)if(r[0]<0){const vs=r.map(x=>-1-x);if(vs.length===1)units.push(vs[0]);else if(vs.length===2){pairs[vs[0]].push(vs[1]);pairs[vs[1]].push(vs[0])}else if(vs.length===3){for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!=j)thirds[N*vs[i]+vs[j]].push(vs[3-i-j])}else throw Error("negative arity")}
return function search(guard,cap){
const clock=Date.now(),hit=new Uint8Array(M),free=new Uint8Array(pos.map(r=>r.length)),value=new Int8Array(N),buckets=Array.from({length:18},()=>new Uint32Array(W)),trail=[],red=[],tape=new Uint16Array(cap);let n=0,conflict=0,forced=0,branch=0,maxdepth=0;
for(let e=0;e<M;e++)buckets[free[e]][e>>5]|=1<<(e&31);
function alter(v,c,dir){for(let e of incident[v]){let j=e>>5,m=1<<(e&31),s=free[e];if(!hit[e])buckets[s][j]&=~m;free[e]-=dir;if(c===1)hit[e]+=dir;if(!hit[e])buckets[free[e]][j]|=m}}
function place(v,c){if(value[v]){if(value[v]!=c)throw Error("inconsistent place");return}value[v]=c;alter(v,c,1);trail.push(v)}
function paint(v){if(value[v])throw Error("selected nonfree");place(v,1);for(let u of pairs[v])place(u,-1);for(let p of red)for(let u of thirds[N*v+p])place(u,-1);red.push(v)}
function undo(mark,nred){while(trail.length>mark){let v=trail.pop();alter(v,value[v],-1);value[v]=0}red.length=nred}
function walk(depth){if(n===cap)throw Error("NODE_CAP");let r=-1,count=-1;find:for(let k=0;k<18;k++)for(let j=0;j<W;j++){let x=buckets[k][j];if(x){r=(j<<5)+31-Math.clz32(x&-x);count=k;break find}}if(r<0)throw Error("SAT");tape[n++]=r+1;maxdepth=Math.max(maxdepth,depth);if(!count){conflict++;return}if(count===1)forced++;else branch++;const m=trail.length,nr=red.length;
for(let v of pos[r])if(!value[v]){const k=trail.length,j=red.length;paint(v);walk(depth+1);undo(k,j);place(v,-1)}
undo(m,nr)}
for(let v of units)place(v,-1);for(let l of guard)if(l<0)place(-l-1,-1);for(let l of guard)if(l>0)paint(l-1);
try{walk(0)}catch(e){if(e.message==="NODE_CAP")return {status:"bounded",n,cap,ms:Date.now()-clock};throw e}
const u=new Uint8Array(2*n);for(let i=0;i<n;i++){u[i*2]=tape[i]&255;u[i*2+1]=tape[i]>>8}return{status:"original-only-exclusion",n,conflict,forced,branch,maxdepth,ms:Date.now()-clock,u}}
}

function independentOriginal(formula){const n=278,edge=formula.filter(c=>c.every(x=>x>0)).map(c=>c.map(x=>x-1)),bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),neg=formula.filter(c=>c.every(x=>x<0)),mask=edge.map(c=>c.reduce((m,v)=>m|bit[v],0n)),pair=Array(n).fill(0n),triple=Array(n*n).fill(0n);let unit=0n;for(let r of neg){let c=r.map(x=>-x-1);if(c.length==1)unit|=bit[c[0]];else if(c.length==2){pair[c[0]]|=bit[c[1]];pair[c[1]]|=bit[c[0]]}else{if(c.length!=3)throw Error("arity");for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)triple[c[i]*n+c[j]]|=bit[c[3-i-j]]}}
return function(raw,g){const words=raw.length/2;if(!Number.isInteger(words))throw Error("framing");let cursor=0,b=0,f=0,k=0,depth=0;const rs=[];function paint(bs,x){if(bs&bit[x])throw Error("illegal red");let y=bs|pair[x];for(let p of rs)y|=triple[x*n+p];return y}function visit(rm,bs){if(cursor>=words)throw Error("tree exhausted");const e=(raw[2*cursor]|raw[2*cursor+1]<<8)-1;cursor++;if(!edge[e]||(mask[e]&rm))throw Error("edge");let forks=0;depth=Math.max(depth,rs.length);for(let x of edge[e])if(!(bs&bit[x])){const bb=paint(bs,x);rs.push(x);visit(rm|bit[x],bb);rs.pop();bs|=bit[x];forks++}if(forks===0)k++;else if(forks===1)f++;else b++}
let blue=unit,red=0n;for(let x of g)if(x<0)blue|=bit[-x-1];for(let x of g)if(x>0){blue=paint(blue,x-1);rs.push(x-1);red|=bit[x-1]}const nr=rs.length;visit(red,blue);if(cursor!==words)throw Error("surplus tape");return{nodes:cursor,conflicts:k,forced:f,branch:b,maxdepth:depth-nr}}}

const [mode, formulaPath, rootsPath, targetsPath, idText, outputPath, limitText] = process.argv.slice(2);
const formulaBytes=fs.readFileSync(formulaPath), rootBytes=fs.readFileSync(rootsPath);
if (sha(formulaBytes)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729' || sha(rootBytes)!=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612') throw Error('Canonical input hash mismatch');
const formula=formulaBytes.toString().trimEnd().split('\n').slice(1).map(l=>l.trim().split(/\s+/).map(Number).slice(0,-1));
const roots=JSON.parse(rootBytes),targets=JSON.parse(fs.readFileSync(targetsPath)),entry=targets[Number(idText)];
if (entry.id!==Number(idText)||!entry.descendants.length||!entry.descendants.every(i=>entry.guard.join(',')===roots[i].slice(0,entry.depth).join(','))) throw Error('Invalid prefix coverage');
let bytes;
if(mode==='search'){
 const run=signedProducer(formula)(entry.guard,Number(limitText));
 if(run.status!=='original-only-exclusion'){console.log(JSON.stringify(run));process.exit(2)}
 bytes=run.u;fs.writeFileSync(outputPath,bytes);
}else if(mode==='verify'){bytes=fs.readFileSync(outputPath)}else{throw Error('Expected search or verify')}
const r=independentOriginal(formula)(bytes,entry.guard);
console.log(JSON.stringify({id:entry.id,guard:entry.guard,descendants:entry.descendants,sha256:sha(bytes),...r}));
