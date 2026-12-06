#!/usr/bin/env node
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { createHash } from 'node:crypto';

const directory = path.dirname(fileURLToPath(import.meta.url));
const [repository, sources, ...extra] = process.argv.slice(2);
if (!repository || !sources || extra.length) throw Error('usage: node check-vertices.mjs PATH_TO_MATH_WORK GENERATED_DIRECTORY');
const pins = JSON.parse(fs.readFileSync(path.join(directory,'origins.json'),'utf8'));
const modules = JSON.parse(fs.readFileSync(path.join(directory,'modules.json'),'utf8'));
const expected = JSON.parse(fs.readFileSync(path.join(directory,'vertex-equalities.json'),'utf8'));
function git(data) { return createHash('sha1').update('blob '+data.length+'\0').update(data).digest('hex'); }
function getGeometry(oid) {
  const record = pins.pins[oid];
  const data = execFileSync('git',['-C',repository,'cat-file','blob',record.ref+':'+record.path]);
  assert.equal(git(data),oid);
  return JSON.parse(data);
}
function endpointAudit(poly, tri) {
  const packed = poly.vertices.map(vector => vector.reduce((n, x, i) => {
    if (!Number.isSafeInteger(x) || x < 0 || 256*x >= 16384) throw Error('invalid vertex');
    return n + (BigInt(256*x) << BigInt(14*i));
  }, 0n));
  const chartArrays = new Map(), checked = {}, kinds = {};
  function literal(source, name) {
    if (!/^[A-Za-z][A-Za-z0-9_]*$/.test(name)) throw Error('unexpected array identifier '+name);
    const match = source.match(new RegExp('^(?:private )?def '+name+' : Array ℕ := #\\[([0-9, ]*)\\]$','m'));
    if (!match) throw Error('unresolved numeric array '+name);
    return match[1].split(',').map(n=>BigInt(n.trim()));
  }
  function visit(moduleName, source) {
    const charts = /^W160C(\d+)Charts$/.exec(moduleName);
    if (charts) {
      const ns = 'W160Conic'+charts[1];
      if (!source.includes('namespace '+ns+'\n')) throw Error(ns);
      chartArrays.set(ns+'.rootWeights',literal(source,'rootWeights'));
      return;
    }
    const root = /^Root(\d+)$/.exec(moduleName);
    if (!root) return;
    const id=Number(root[1]);
    const decl = source.match(/^theorem sparse_root\s*:\s*(?:W160TenCover\.)?Good\s+([A-Za-z][A-Za-z0-9_.]*)\s*:=/m);
    if (!decl || !source.includes('namespace W160TenRoot'+id+'\n')) throw Error('unexpected theorem in '+moduleName);
    const symbol=decl[1], arr=symbol.includes('.') ? chartArrays.get(symbol) : literal(source,symbol);
    if (!arr || arr.length!==10 || arr.some((n,i)=>n!==packed[tri.simplices[id][i]])) {
      throw Error('vertex order differs at '+moduleName+' / '+symbol);
    }
    if (Object.hasOwn(checked,id)) throw Error('multiple exports: '+id);
    checked[id]=symbol;
    const kind=symbol.includes('.') ? 'qualified chart rootWeights' : symbol.replace(/[0-9]+/g,'N');
    kinds[kind]=(kinds[kind]??0)+1;
  }
  return {visit,checked,kinds};
}
const audit=endpointAudit(getGeometry(pins.constants.poly),getGeometry(pins.constants.tri));
for (const name of modules.order) {
  if (!/^Root\d+$/.test(name) && !/^W160C\d+Charts$/.test(name)) continue;
  const data=fs.readFileSync(path.join(sources,name+'.lean'));
  assert.equal(git(data),modules.modules[name]);
  audit.visit(name,data.toString('utf8'));
}
assert.deepEqual(audit.checked,expected.exported_arrays);
assert.deepEqual(audit.kinds,expected.shape_counts);
assert.equal(Object.keys(audit.checked).length,991);
console.log('Verified 9,910 packed vertex equalities at 991 exported Good terms.');
