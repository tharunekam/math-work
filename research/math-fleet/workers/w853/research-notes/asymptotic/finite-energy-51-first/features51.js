"use strict";
const fs=require('node:fs'),z=require('node:zlib'),path=require('node:path'),L=Number(process.argv[2]),file=process.argv[3]||'local',count=Number(process.argv[4]||1000);
const input=JSON.parse(fs.readFileSync('saved/'+file+'-'+L+'.json')),t=require('./research-notes/asymptotic/references51');
const ref=JSON.parse(z.gunzipSync(fs.readFileSync(fs.existsSync('saved/v8-initial-planes51.json.gz')?'saved/v8-initial-planes51.json.gz':'saved/initial-planes51.json.gz'))),planes=[...ref.fixed,...ref.rest.slice(0,count)];
const signed=require('./passing-shells.json').find(v=>v.L===L);planes.push(...JSON.parse(z.gunzipSync(fs.readFileSync('saved/all-trained.json.gz'))).slice(0,signed.trained));
const result=t.features(L,input.local,input.cuts,planes),axes=require('./prior-selections.json')[Math.max(56,Math.min(70,L))].directions,dim=6+planes.length;
const ds=new Map();function add(a){while(a.length<dim)a.push(0);ds.set(a.join(','),a);}
for(let i=0;i<dim;i++)add(Array.from({length:dim},(_,k)=>Number(k===i)));for(const a of axes)add(a.slice());
const o={n:51,L,features:result.C,tests:result.tests,directions:[...ds.values()],refCount:planes.length};
fs.writeFileSync('saved/features-'+file+'-'+L+'.json.gz',z.gzipSync(JSON.stringify(o)));
console.log(L,planes.length,o.tests.length,o.directions.length);
