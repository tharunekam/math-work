#!/usr/bin/env node
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const dir = path.dirname(fileURLToPath(import.meta.url));
const [repository, destination, ...extra] = process.argv.slice(2);
if (!repository || !destination || extra.length) {
  throw Error('usage: node materialize.mjs PATH_TO_MATH_WORK OUTPUT_DIRECTORY');
}
const manifest = JSON.parse(fs.readFileSync(path.join(dir, 'origins.json'), 'utf8'));
const expected = JSON.parse(fs.readFileSync(path.join(dir, 'modules.json'), 'utf8'));
const sha = s => createHash('sha256').update(s).digest('hex');
const git = s => createHash('sha1').update('blob '+Buffer.byteLength(s)+'\0').update(s).digest('hex');
const cache = new Map();
function read(oid) {
  if (cache.has(oid)) return cache.get(oid);
  const record = manifest.pins[oid];
  if (!record) throw Error('no origin for object '+oid);
  const content = execFileSync('git',['-C',repository,'cat-file','blob',record.ref+':'+record.path],
    {maxBuffer: 32*1024*1024}).toString('utf8');
  assert.equal(Buffer.byteLength(content), record.size);
  assert.equal(git(content),oid);
  cache.set(oid,content);
  return content;
}
fs.mkdirSync(destination,{recursive:true});
function write(name, source) {
  if (!/^[A-Za-z][A-Za-z0-9_]*$/.test(name)) throw Error('invalid module '+name);
  const output = path.join(destination,name+'.lean');
  if (fs.existsSync(output)) assert.equal(fs.readFileSync(output,'utf8'),source,output);
  else fs.writeFileSync(output,source,{flag:'wx'});
}
function reproduce(get, rows, constants, digest, git, count, writeModule = () => {}) {
  const parsable = s => JSON.parse(s.replace(/(\[\s*)([0-9]+)(\s*,\s*\[)/g,'$1"$2"$3'));
  const origin = get(constants.direct);
  const mkRoot = new Function(origin.slice(origin.indexOf('function makeRoot'), origin.indexOf('if (require.main'))+';return makeRoot;')();
  const conic = get(constants.cone);
  const mkCone = new Function(conic.slice(conic.indexOf('function emitRoot'),conic.indexOf('const here='))+';return emitRoot;')();
  const fine = get(constants.fine);
  const mkFine = new Function(fine.slice(fine.indexOf('function makeRoot'),fine.indexOf('const dir='))+';return (cert,p,t,g,trees)=>generateFine(cert,p,t,g,trees,makeRoot,emitRoot);')();
  const P=JSON.parse(get(constants.poly)), T=JSON.parse(get(constants.tri)), G=JSON.parse(get(constants.sym)), E=P.graphs.find(g=>g.key===P.target).edges;
  const tables={cone:JSON.parse(get(constants.cone_inputs)),fine:JSON.parse(get(constants.fine_inputs))};
  const merged=new Map(), output=[], imports={}, packets=new Map();
  for(const row of rows) {
    const id=row.id, mod='Root'+id, name=mod+'.lean';
    const packet=row.packet?get(row.packet):null;
    if (packet && !packets.has(row.packet)) {
      if (git(packet)!==row.packet) throw Error('packet '+id);
      packets.set(row.packet, row.kind==='direct' ? parsable(packet) : JSON.parse(packet));
    }
    let files, order;
    if(row.kind==='direct'){
      const point=T.simplices[id].map(v=>P.vertices[v].map(x=>256*x));
      files={[name]:mkRoot(id,packets.get(row.packet)[id],point,E).source};order=[mod];
    } else if(row.kind==='literal'){
      files={[name]:get(row.source.git)};order=[mod];
    } else if(row.kind==='cone'){
      const out=mkCone(JSON.parse(packet),P,T,G);files=out.files;order=out.build;
      if(JSON.stringify(out.donors)!==JSON.stringify(row.donors))throw Error('cone donors '+id);
    } else if(row.kind==='fine'){
      const trees={};for(const d of [id,629])Object.assign(trees,parsable(get(constants.hosted[d])));
      const out=mkFine(JSON.parse(packet),P,T,G,trees);files=out.files;order=out.order;
      if(JSON.stringify(out.whole)!==JSON.stringify(row.donors))throw Error('fine donors '+id);
    } else throw Error('unknown origin');
    if(row.modules && JSON.stringify(order)!==JSON.stringify(row.modules))throw Error('private module order '+id);
    for(const moduleName of order){
      const file=moduleName+'.lean',src=files[file],sha=digest(src),oid=git(src),bytes=count(src);
      let pin=tables[row.kind]?.[id]?.sources?.[file];
      if(moduleName===mod)pin={bytes:row.source.bytes,sha256:row.source.sha256,git_blob:row.source.git};
      if(!pin||sha!==pin.sha256||oid!==pin.git_blob||bytes!==pin.bytes)throw Error('source bytes '+file);
      if(merged.has(moduleName) && merged.get(moduleName)!==oid)throw Error('different byte definitions at '+moduleName);
      if (!merged.has(moduleName)) writeModule(moduleName,src);
      merged.set(moduleName,oid);
      imports[moduleName]=[...src.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    }
    if(!files[name].includes('namespace W160TenRoot'+id+'\n')||!/^theorem sparse_root\s*:/m.test(files[name]))throw Error('missing declaration '+id);
    output.push({id,kind:row.kind,bytes:row.source.bytes,root:row.source.git,module_count:order.length});
  }
  return {output,imports,modules:Object.fromEntries(merged)};
}
const actual = reproduce(read, manifest.rows, manifest.constants, sha, git, Buffer.byteLength, write);
assert.deepEqual(actual.modules,expected.modules);
assert.deepEqual(actual.imports,expected.imports);
assert.equal(actual.output.reduce((t,row)=>t+row.bytes,0),expected.counts.source_bytes);
const available = new Set();
for (const [name,pin] of Object.entries(manifest.shared_sources)) {
  const source = read(pin.git_blob);
  assert.equal(sha(source),pin.sha256);
  write(name,source);
  available.add(name);
}
for(const moduleName of expected.order) {
  assert(!available.has(moduleName),moduleName);
  for(const support of actual.imports[moduleName]) assert(available.has(support),moduleName+' imports '+support);
  available.add(moduleName);
}
const omitted = new Set(manifest.geometry_ids);
for (let n=0;n<1006;n++) assert.equal(available.has('Root'+n),!omitted.has(n),'coverage '+n);
console.log(JSON.stringify({targets:actual.output.length,target_source_bytes:expected.counts.source_bytes,
  distinct_generated:Object.keys(actual.modules).length,shared_core:Object.keys(manifest.shared_sources).length,
  named_ordinary:expected.counts.ordinary}));
