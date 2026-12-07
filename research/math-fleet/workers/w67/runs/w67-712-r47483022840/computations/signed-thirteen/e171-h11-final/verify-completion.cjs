'use strict';
const fs=require('node:fs'),zlib=require('node:zlib'),path=require('node:path'),p=n=>path.join(__dirname,n);
function read(n){return fs.readFileSync(p(n));}
function words(n){let b=read(n);if(n.endsWith('.gz'))b=zlib.gunzipSync(b);return b.toString('utf8').trim().split(/\s+/);}
function fun(n,expr){return new Function(read(n).toString('utf8')+'\n;return '+expr)();}
const full=fun('rooted.js','allRooted10'),small=fun('rooted72-exact.js','allRooted10');
const which=process.argv[2]||'all';
function check(e,W,step,f,old){const r=[];for(let i=0;i<W.length;i+=step){const t=f(W,e,i,Math.min(i+step,W.length));delete t.parents;r.push(t);}const expected=JSON.parse(read(old));if(JSON.stringify(r)!==JSON.stringify(expected))throw Error('replay differs at E'+e);console.log(JSON.stringify({E:e,classes:W.length,batches:r.length}));}
if(which==='all'||which==='73')check(73,words('E73-H6.txt'),200,full,'root73.json');
if(which==='all'||which==='74')check(74,words('E74-H8.txt'),25,full,'root74.json');
if(which==='all'||which==='72')require('./verify-direct72.cjs');
