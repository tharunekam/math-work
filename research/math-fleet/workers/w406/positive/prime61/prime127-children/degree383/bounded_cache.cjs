'use strict';
const fs=require('node:fs'), path=require('node:path'), Module=require('node:module'), crypto=require('node:crypto');
const name=path.resolve(process.env.W406_PRICING_DIRECTORY || __dirname,'high_horizon.cjs'), source=fs.readFileSync(name,'utf8');
const target='const primeCache = new Map();', replacement='const primeCache = new class extends Map { set(k,v){if(this.size>=49152&&!this.has(k))this.clear();return super.set(k,v)} };';
if(source.split(target).length!==2)throw Error('expected one memo table');
const m=new Module(name,module);m.filename=name;m.paths=Module._nodeModulePaths(path.dirname(name));Module._cache[name]=m;m._compile(source.replace(target,replacement),name);m.loaded=true;
