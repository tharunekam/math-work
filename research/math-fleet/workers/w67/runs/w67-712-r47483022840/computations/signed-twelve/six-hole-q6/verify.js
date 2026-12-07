
const fs=require('node:fs'),assert=require('node:assert/strict'),read=n=>JSON.parse(fs.readFileSync(__dirname+'/'+n,'utf8'));
const words=fs.readFileSync(__dirname+'/E73-H4.txt','utf8').trim().split(/\s+/);
const {independentLast}=require('./raw.js');
for(const broader of [false,true]){
 const moduleFile=broader?'./broad.js':'./marked.js',expected=read(broader?'broad.json':'terminal.json');
 const {restoreFirst130,final130}=require(moduleFile),a=restoreFirst130(words,1);
 assert.deepEqual(a.tot,expected.first);assert.deepEqual(a.roster,expected.roster);
 for(const [i,c]of a.roster.entries()){
  const x=final130(c,1),y=independentLast(c,1);assert.deepEqual(x.stats,expected.term[i]);assert.deepEqual(y.stats,expected.other[i]);
  assert.equal(x.stats.eligible,y.stats.eligible);assert.equal(y.stats.k4Free,0);
 }
 console.log(JSON.stringify({broader,parents:a.roster.length,eligible:expected.other.reduce((s,x)=>s+x.eligible,0)}));
}
