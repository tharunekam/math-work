'use strict';
function confirm100(raw,packets,strict=true){const p=[],t=[],sCache=new Map(),result={excluded:0,pending:[],rows:0},seen=new Set,cache=new Map;
for(let i=0;i<11;i++)for(let j=i+1;j<11;j++){p.push((1<<i)|(1<<j));for(let k=j+1;k<11;k++)t.push((1<<i)|(1<<j)|(1<<k));}
const faces=t.map(y=>p.map((e,i)=>(e&y)===e?i:-1).filter(i=>i>=0));
function shape(mask){if(sCache.has(mask))return sCache.get(mask);if(!Number.isInteger(mask)||mask<=0||mask>=2048)throw Error('mask bounds');let ps=p.map((a,i)=>(a&mask)===a?i:-1).filter(i=>i>=0),ts=t.map((a,i)=>(a&mask)===a?i:-1).filter(i=>i>=0);
if(![3,6,10,15].includes(ps.length))throw Error('subset size');let tri=ts.map(i=>ps.reduce((v,e,j)=>(p[e]&t[i])===p[e]?v|(1<<j):v,0)),s={ps,ts,tri};sCache.set(mask,s);return s;}
function opt(s,mask){const key=s.ps.length+'/'+mask;if(cache.has(key))return cache.get(key);let best=0;for(let q=0;q<1<<s.ps.length;q++){let k=0;for(let j=q;j;j&=j-1)k++;if(k<=best)continue;let ok=true;for(let t=0;t<s.ts.length;t++)if((mask>>t&1)&&(q&s.tri[t])===s.tri[t]){ok=false;break;}if(ok)best=k;}cache.set(key,best);return best;}
for(let packet of packets){const n=161567;if(packet.schema!=='w67-s12-saturated133-max-deletion-100-v1'||packet.parent_catalogue!=='43214f9e5be2d6c8032983e64cbd689ed91675a0'||raw.length!==n*21||packet.first<0||packet.stop>n||packet.stop-packet.first!==packet.rows.length)throw Error('packet');
for(let i=packet.first;i<packet.stop;i++){const id=i;if(seen.has(id))throw Error('duplicate');seen.add(id);result.rows++;let q=packet.rows[i-packet.first];if(q===null){result.pending.push(id);continue;}const b=Uint8Array.from({length:165},(_,j)=>raw[21*i+(j>>3)]>>(j&7)&1);if(b.reduce((a,b)=>a+b,0)!==100)throw Error('core edge count');
const c=new Uint8Array(55);for(let j=0;j<165;j++)if(b[j])for(let e of faces[j])c[e]++;const floor=Array.from(c,z=>Math.max(0,3-z)),base=floor.reduce((a,b)=>a+b,0),used=new Uint32Array(55),den=q.sets?1:q.den;
if(!Number.isSafeInteger(den)||den<=0)throw Error('denominator');let additional=0;
for(let [mask,wt] of (q.sets?q.sets.map(m=>[m,1]):q.weights)){if(!Number.isSafeInteger(wt)||wt<=0||wt>den)throw Error('weight');let s=shape(mask),code=0;for(let j=0;j<s.ts.length;j++)code|=b[s.ts[j]]<<j;let d=-6*opt(s,code);for(let e of s.ps){used[e]+=wt;if(used[e]>den)throw Error('overpacked');d+=9-c[e]-floor[e];}additional+=wt*d;}
if(base*den+additional<=4*den)throw Error('insufficient lower bound');result.excluded++;}}
if(strict&&seen.size!==161567)throw Error('incomplete catalogue');return result;}

function input(path){const fs=require('node:fs'),zlib=require('node:zlib'),crypto=require('node:crypto'),cp=fs.readFileSync(path);if(crypto.createHash('sha256').update(cp).digest('hex')!=='be3e49af606588d24856ed90975c343d65ac57a4eb0ec3aac9ae7e648ef2f97b')throw Error('wrong joined mask archive');const raw=zlib.gunzipSync(cp);if(crypto.createHash('sha256').update(raw).digest('hex')!=='acdd50c3d11b0fd848348a581af2fdc5e9523e6a6e7a09d94907ef0e68caa38f')throw Error('wrong expanded mask archive');return raw;}
if(require.main===module){const fs=require('node:fs');let raw=input(process.argv[2]);const files=process.argv.slice(3).map(p=>JSON.parse(fs.readFileSync(p,'utf8')));const r=confirm100(raw,files);console.log(JSON.stringify(r,null,2));}
