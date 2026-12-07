'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),zlib=require('node:zlib');
const {fromInputs}=require('./past-graph.cjs');
const dir=process.argv[2];if(!dir)throw Error('usage: node replay-past.cjs path/to/finite-energy-51-corrected [energy ...]');
const hashes={
  "portable-graph.js": "baeaccfc3a169569760aeeb3590f8ae0392778f3",
  "cell-runtime.js": "498aab0a3733d325e40cdacc1cad2db42eea87f1",
  "kernel-modules-and-derived.json.gz.b64": "36c2abf205bc6d693ea95fc317388581031570a4",
  "prefix-inputs.json.gz.b64": "b81cfb59f15054a95c0d7e9e0c5d4b4221b53c7b",
  "assignment-and-scalars.json.gz.b64": "8fdfa69bd9220b65c419235e7d787f789850e9ae",
  "compact-planes.json.gz.b64": "5974df82c5f7eda0836c5e8a7328f678286b03d9",
  "primitive-gram.json.gz.b64": "4840ccee982aedb54ba8c587dcb3ce38414076e0",
  "direction-panels.json.gz.b64": "b757148c90c92e81c0ff8d34e557cc3aa7c00c8b",
  "reference-centers.json.gz.b64": "494a50753ac3ced686c13ca7e5c23a86aff935ca",
  "containment.json": "7306f4bbbf287576f9340832dbd3419cdd1351d7",
  "prior-40.json": "fd64309d3e800f8b28a55aac40c811366a7dea5e",
  "prior-42.json.gz.b64": "1bd9964d67a1f9badc835f567f685ff970fbcc93",
  "prior-44.json.gz.b64": "5aa2cb8eda6e86ffb0d918e650804d948adef9bd",
  "prior-46.json.gz.b64": "59386b2fdfd593a355b065d422f9ecd8d78891d4",
  "prior-48.json.gz.b64": "5fe7efcb3a42c1e36cbf446211d9598dbe43b830",
  "prior-52.json.gz.b64": "66064ddcce4114016d8cc80e5c3760c40e02d265"
};
function source(filename) {
 let name=filename;
 if(!(name in hashes))name+='.gz.b64';
 if(!(name in hashes))throw Error('source absent from manifest '+filename);
 const b=fs.readFileSync(path.join(dir,name));
 const oid=crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
 if(oid!==hashes[name])throw Error('incorrect source '+name);
 return name.endsWith('.gz.b64')?zlib.gunzipSync(Buffer.from(b.toString('ascii'),'base64')).toString('utf8'):b.toString('utf8');
}
const json=k=>JSON.parse(source(k+'.json'));
const io={program:source('portable-graph.js'),cellprogram:source('cell-runtime.js'),prefix:json('prefix-inputs'),assignment:json('assignment-and-scalars'),planes:json('compact-planes'),gram:json('primitive-gram'),repairs:json('kernel-modules-and-derived').data['repairs.json'],axes:json('direction-panels')[56].directions,centers:json('reference-centers'),containment:json('containment')};
const selected=process.argv.length>3?process.argv.slice(3).map(Number):[40,42,44,46,48,52];
for(const L of selected){
 if(![40,42,44,46,48,52].includes(L))throw Error('unsupported energy '+L);
 io.cuts=json('prior-'+L);
 console.log(JSON.stringify(fromInputs(L,io)));
}
