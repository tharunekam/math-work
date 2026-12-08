const fs=require('node:fs'),path=require('node:path'),base=__dirname;
const {encode}=require('./encode.cjs'),make=require('./inputs/pairs.cjs'),makeEngine=require('./inputs/triangles.cjs'),check=require('./basis/check.cjs');
const read=f=>JSON.parse(fs.readFileSync(path.join(base,f),'utf8'));
const {L,o}=make(read('inputs/graded-input.json'),read('inputs/rank19-input.json'),read('inputs/prior-rows.json'));
const engine=makeEngine(L,o);
function verify(id,dir){const data=read('models/p'+id+'.json');data.star=require('./star.cjs')(data,L,engine);
const model=encode(data),root=path.join(base,dir),names=fs.readdirSync(root).filter(x=>/^proof-\d+\.drup$/.test(x)).sort((a,b)=>parseInt(a.slice(6))-parseInt(b.slice(6))),proof=names.flatMap(f=>fs.readFileSync(path.join(root,f),'utf8').trimEnd().split('\n').map(l=>{const a=l.split(' ').map(Number);if(a.pop()!==0)throw Error('bad proof line');return a;}));return {profile:id,highMasks:data.shell.length,clauseCount:model.clauses.length,...check(model,proof)};}
for(const id of read('star-profiles.json'))console.log(JSON.stringify(verify(id,'traces/'+id)));
