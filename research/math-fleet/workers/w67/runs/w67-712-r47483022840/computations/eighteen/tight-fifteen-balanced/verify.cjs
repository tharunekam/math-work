'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib');
const read=(name)=>fs.readFileSync(path.join(__dirname,name));
function words(name){let b=read(name);if(name.endsWith('.gz'))b=zlib.gunzipSync(b);return b.toString('utf8').trim().split(/\s+/);}
function fn(name,id){return new Function(read(name).toString('utf8')+'\nreturn '+id)();}
function eq(a,b){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(JSON.stringify({got:a,expected:b}));}
const high=words('E133-H11.txt.gz');
const uu=fn('universal-uu.js','highBalanced')(high,133,11,0,high.length);
const uv=fn('maximal-uu-uv.js','highBalanced')(high,133,10,0,high.length);
eq([uu.counts.orientations,uu.summaries['0/0'].first.degreeChoices,uu.summaries['0/0'].first.legal],[7852,525756,0]);
eq([uv.counts.orientations,...['0/0','0/1'].flatMap(k=>[uv.summaries[k].first.degreeChoices,uv.summaries[k].first.legal])],[13915,7189119,0,162342,0]);
const replay=fn('independent.js','(function(word,h){const M=model(12,word),totals=[0,0,0,0,0];split(M,h,h,R=>{totals[0]++;const a=independentOne(word,R,h,171,12,35,74,36);totals[1]+=a.choices;totals[2]+=a.legal;if(h===10){const b=independentOne(word,R,h,170,10,36,74,36);totals[3]+=b.choices;totals[4]+=b.legal;}});return totals;})');
for(const h of [10,11]){const st=[0,0,0,0,0];for(const w of high){const r=replay(w,h);for(let j=0;j<5;j++)st[j]+=r[j];}eq(st,h===10?[13915,7189119,0,162342,0]:[7852,525756,0,0,0]);}
const descendants=words('E132-H8-canonical.txt');
const terminal=fn('odd-uv.js','highBalanced')(descendants,132,8,0,descendants.length);
eq([descendants.length,terminal.counts.orientations,terminal.counts.markedOrientations,terminal.summaries['0/1'].first.degreeChoices,terminal.summaries['0/1'].first.legal],[211,305,305,127062,0]);
const roots=[[98,[4],'E98-H4.txt'],[99,[5],'E99-H5.txt'],[100,[5,7],'E100-H7.txt'],[101,[7],'E101-H7.txt']];
const direct=fn('independent.js','directUv');
const collect=fn('collect-canonical.js','(function(w,h,e){const M=model(11,w),D=[];split(M,h,h,r=>D.push([0,...r]));return D.length?collect132([w],D,e,h).words:[];})');
const unique=new Set,proof=[];
for(const [e,hs,file] of roots){const w=words(file),r=direct(w,e,hs);proof.push([e,r]);for(const word of w)for(const h of hs)for(const x of collect(word,h,e))unique.add(x);}
eq([...unique].sort(),descendants);eq(proof,JSON.parse(read('direct-labelled.json')));
console.log(JSON.stringify({higher133:[uu.summaries,uv.summaries],classes:unique.size,terminal:terminal.summaries,rooted:proof}));
