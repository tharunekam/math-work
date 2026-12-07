'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const {makeContext}=require('./opposite.cjs');
const {independentTails}=require('./independent.cjs');
const {enumerateMode}=require('./enumerate.cjs');
const {speedWord,fastStats}=require('./fast-opposite.cjs');
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,'equality-22-through-24.json'),'utf8'));
const ctx=makeContext();let boards;
const physical=independentTails(ctx,w=>boards.push(w.toString()));
const parts=new Map([[22,[[9,1],[10,3],[11,6],[12,4],[13,1],[14,1]]],
  [23,[[10,1],[11,1],[12,1],[13,1],[14,1]]],[24,[[11,1],[12,1],[13,1],[14,1]]]]);
const result={population:40,width:90,sides:[]};
for(const [target,layout] of parts){
  boards=[];const proof=fastStats(),before=physical.result.physicalBoards;
  for(const [a,n] of layout)for(let i=0;i<n;i++)
    enumerateMode(a,target-a,i,n,w=>speedWord(w,40-target,ctx,proof,undefined,physical.check));
  boards.sort((x,y)=>BigInt(x)<BigInt(y)?-1:1);
  const distinct=new Set(boards);
  assert.equal(distinct.size,boards.length);
  let min=90,max=0;
  for(const decimal of boards){
    const word=BigInt(decimal),digits=word.toString(2);
    assert.equal(digits.replace(/0/g,'').length,40);
    assert.equal((word&((1n<<45n)-1n)).toString(2).replace(/0/g,'').length,target);
    assert.ok(digits.length<=90);
    for(let d=1n;3n*d<90n;d++)assert.equal(word&(word>>d)&(word>>(2n*d))&(word>>(3n*d)),0n);
    const span=digits.replace(/0+$/,'').length;min=Math.min(min,span);max=Math.max(max,span);
  }
  result.sides.push({leftPopulation:target,rightPopulation:40-target,
    summary:{left:proof.words,active:proof.active,phys:physical.result.physicalBoards-before,unique:distinct.size,
      count:boards.length,min:boards.length?min:null,max:boards.length?max:null},boards});
}
assert.deepEqual(result,expected);
console.log(JSON.stringify(result.sides.map(x=>({left:x.leftPopulation,...x.summary})),null,2));
