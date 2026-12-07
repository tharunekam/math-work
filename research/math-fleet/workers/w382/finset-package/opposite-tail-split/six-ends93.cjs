'use strict';
const {makeContext,population}=require('./opposite.cjs');
const {enumerateMode}=require('./enumerate.cjs');
const {speedWord,fastStats}=require('./fast-opposite.cjs');
const {independentTails}=require('./independent.cjs');
function context93(middle,capacity){
 const full=(1<<20)-1,rules=[],singles=[],reject=[],blockFar=[];
 for(let d=1;3*d<93;d++)for(let a=0;a+3*d<93;a++){
   let l=0,h=0,e=0,f=0,ignored=false,onlyLeft=true;
   for(let j=0;j<4;j++){
     const q=a+j*d;
     if(q<22)l|=1<<q;else if(q<45)h|=1<<(q-22);
     else{onlyLeft=false;if(q<48){if(!(middle&(1<<(q-45))))ignored=true;}
       else if(q<70)e|=1<<(q-48);else if(q<90)f|=1<<(q-70);}
   }
   if(ignored||onlyLeft)continue;
   const count=population(f);
   if(!e&&!f){reject.push([l,h]);continue;}
   if(!e&&count===1){blockFar.push([l,h,f]);continue;}
   if(count===4)continue;
   if(!f&&population(e)===1)singles.push([l,h,e]);
   rules.push([l,h,e,f,count]);
 }
 function baseFar(word){
   const lo=word%(1<<22),hi=Math.floor(word/(1<<22));let avail=full;
   for(const [l,h] of reject)if((l&lo)===l&&(h&hi)===h)return -1;
   for(const [l,h,f] of blockFar)if((l&lo)===l&&(h&hi)===h)avail&=~f;
   return avail;
 }
 return{full,capacity,rules,singles,baseFar};
}
function sixEngine(m){
 const source=makeContext(),ctx=context93(m,source.capacity);let words=[];
 const physical=independentTails(ctx,w=>{let r=0n,y=w;for(let i=0;i<93;i++){r=(r<<1n)|(y&1n);y>>=1n;}words.push(String(r<w?r:w));},
   {width:93,nearStart:48,farStart:70,fixed:(BigInt(m)<<45n)|(7n<<90n)});
 return (a,even,part,parts)=>{
   const g=39-a-population(m),stats=fastStats(),before=physical.result.physicalBoards;let eligible=0;words=[];
   if(g+3>a||g<0)return {middle:m,a,even,part,parts,eligible,near:0,residual:0,physical:0,boards:[]};
   enumerateMode(even,a-even,part,parts,w=>{if(w%8!==7)throw Error('prefix');eligible++;speedWord(w,g,ctx,stats,undefined,physical.check);},true);
   return {middle:m,a,even,part,parts,eligible,near:stats.nearNodes,residual:stats.active,physical:physical.result.physicalBoards-before,
      boards:[...new Set(words)].sort((s,t)=>BigInt(s)<BigInt(t)?-1:1)};
 };
}
function plan93(){const plan=[];for(let m=0;m<8;m++)for(let a=20;a<=24;a++){
 if(a===20&&population(m)<2)continue;const parts=a===20?4:1;
 for(let e=a-13;e<=14;e++)for(let p=0;p<parts;p++)plan.push([m,a,e,p,parts]);}return plan;}
module.exports={sixEngine,context93,plan93};
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
 const report=JSON.parse(fs.readFileSync(path.join(__dirname,'six-ends93.json'),'utf8'));
 const cutoff=process.argv[2]===undefined?null:Number(process.argv[2]);let engine,middle=-1,checked=0;
 const plan=plan93();
 for(let i=0;i<plan.length;i++){const [m,a,e,p,k]=plan[i];if(cutoff!==null&&m!==cutoff)continue;
   if(m!==middle){middle=m;engine=sixEngine(m);}assert.deepEqual(engine(a,e,p,k),report.rows[i]);checked++;}
 assert.equal(plan.length,report.rows.length);console.log(JSON.stringify({middle:cutoff,rows:checked}));
}
