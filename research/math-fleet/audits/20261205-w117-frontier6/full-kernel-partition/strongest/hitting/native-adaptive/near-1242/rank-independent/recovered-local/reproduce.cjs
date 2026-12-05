#!/usr/bin/env node
'use strict';
const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path'),zlib=require('node:zlib');
const [engineFile,formulaFile,rosterFile,out,p1,p2,p3,p4,p5]=process.argv.slice(2);
const sha=bytes=>crypto.createHash('sha256').update(bytes).digest('hex');
const eb=fs.readFileSync(engineFile,'utf8'),raw=fs.readFileSync(formulaFile),roster=fs.readFileSync(rosterFile);
if(sha(eb)!=='54c6573a1a7e6ee015753575de3c3507f447cc1f429fb20a239dd398384e62ce'||sha(raw)!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'||sha(roster)!=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612')throw Error('input hash mismatch');
const native=new Function(eb.slice(eb.indexOf('const search = '),eb.indexOf('\nfunction sha('))+';return {search,audit}')();
const rows=raw.toString().trimEnd().split('\n').slice(1).map(x=>x.trim().split(/\s+/).slice(0,-1).map(Number)),root=JSON.parse(roster)[1242];
const makeGuard=function prefixGuard(base,p){const s=new Set(p),g=base.slice(),last=p.at(-1);for(let x=0;x<=last;x++){const physical=277-2*x;g.push(s.has(x)?physical:-physical)}return [...new Set(g)]};
const prefix=[p1,p2,p3,p4,p5].map(Number),guard=makeGuard(root,prefix),answer=native.search(rows,guard,175000);
fs.mkdirSync(out,{recursive:true});const stem=prefix.join('-');
if(answer.model||answer.capped){console.log(JSON.stringify({prefix,capped:answer.capped,model:answer.model}));process.exit(0)}
const data=Buffer.alloc(answer.used*2);answer.words.forEach((w,i)=>data.writeUInt16LE(w,2*i));
const check=native.audit(rows,guard,data);
if(check.open.length||check.nodes!==answer.used||check.conflicts!==answer.conflicts)throw Error('original replay failed');
fs.writeFileSync(path.join(out,stem+'.u16.gz'),zlib.gzipSync(data));
fs.writeFileSync(path.join(out,stem+'.json'),JSON.stringify({prefix,guard,words:answer.used,conflicts:answer.conflicts,sha256:sha(data)},null,2)+'\n');
