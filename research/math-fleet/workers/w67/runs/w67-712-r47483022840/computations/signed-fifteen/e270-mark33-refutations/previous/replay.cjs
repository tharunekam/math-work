const fs=require('node:fs'),path=require('node:path'),base=__dirname,model=require('./affine/model.cjs'),check=require('./affine/rup.cjs');
for(const id of [92,109,135]){
 const dir=path.join(base,'proofs',String(id)),receipt=JSON.parse(fs.readFileSync(path.join(dir,'receipt.json'),'utf8')),folder=path.join(dir,'proof');
 const trace=fs.readdirSync(folder).sort((a,b)=>parseInt(a.slice(6))-parseInt(b.slice(6))).flatMap(f=>fs.readFileSync(path.join(folder,f),'utf8').trimEnd().split('\n').map(s=>{const c=s.split(' ').map(Number);if(c.pop()!==0)throw Error('trace delimiter');return c;}));
 const q=model(id),result=check(q,trace);if(!result.verified||q.variables!==receipt.variables||q.clauses.length!==receipt.clauses||trace.length!==receipt.learned)throw Error('proof mismatch '+id);console.log(JSON.stringify({id,variables:q.variables,clauses:q.clauses.length,steps:trace.length,...result}));
}
