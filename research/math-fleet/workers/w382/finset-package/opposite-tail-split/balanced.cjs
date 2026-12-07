'use strict';
const {makeContext}=require('./opposite.cjs');
const {independentTails}=require('./independent.cjs');
const {speedWord,fastStats}=require('./fast-opposite.cjs');
const {boundaryProjection,makePruner}=require('./boundary-projection.cjs');
const {enumerateMode}=require('./enumerate.cjs');
const layout=[[7,4],[8,32],[9,128],[10,256],[11,256],[12,96],[13,12],[14,1]];
function balancedEngine(){
  const ctx=makeContext(),index=boundaryProjection(20);
  ctx.pruneForWord=makePruner(index,true);
  const mask45=(1n<<45n)-1n;let boards=[];
  const physical=independentTails(ctx,w=>{
    const l=w&mask45,r=w>>45n;let mirror=0n;
    for(let i=0n;i<45n;i++)mirror|=((r>>i)&1n)<<(44n-i);
    if(l<=mirror)boards.push(w.toString());
  });
  return function(a,i,n){
    const proof=fastStats(),before=physical.result.physicalBoards;boards=[];
    const gen=enumerateMode(a,20-a,i,n,w=>speedWord(w,20,ctx,proof,undefined,physical.check));
    boards.sort((x,y)=>BigInt(x)<BigInt(y)?-1:1);
    if(new Set(boards).size!==boards.length)throw Error('duplicate board');
    return {even:a,part:i,parts:n,first:gen.first,stop:gen.stop,leftWords:gen.hits,nearNodes:proof.nearNodes,
      residualStates:proof.active,physicalBoards:physical.result.physicalBoards-before,boards};
  };
}


module.exports={balancedEngine,layout};
if(require.main===module){
const assert=require('node:assert/strict'),fs=require('node:fs');
const all=layout.flatMap(([even,parts])=>Array.from({length:parts},(_,part)=>[even,part,parts]));
function rangeKey(p){return p.join('/');}
const check=process.argv[2]==='--check';
let expected,requested;
if(check){
  expected=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
  requested=expected.rows.map(r=>[r.even,r.part,r.parts]);
  const valid=new Set(all.map(rangeKey)),chosen=new Set(requested.map(rangeKey));
  assert.equal(chosen.size,requested.length);for(const key of chosen)assert.ok(valid.has(key));
}else{
  const start=Number(process.argv[2]??0),stop=Number(process.argv[3]??all.length);
  if(!Number.isInteger(start)||!Number.isInteger(stop)||start<0||start>=stop||stop>all.length)
    throw Error('expected a disjoint half-open range within 0..'+all.length);
  requested=all.slice(start,stop);
}
const run=balancedEngine(),rows=requested.map(p=>run(...p)),report={width:90,leftPopulation:20,rightPopulation:20,rows};
if(check){assert.deepEqual(report,expected);console.log(JSON.stringify({pieces:rows.length,leftWords:rows.reduce((s,r)=>s+r.leftWords,0),canonicalBoards:rows.reduce((s,r)=>s+r.boards.length,0)}));}
else console.log(JSON.stringify(report));

}
