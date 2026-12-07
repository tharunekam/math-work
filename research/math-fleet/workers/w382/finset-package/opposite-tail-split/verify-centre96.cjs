'use strict';
const {boundaryPatterns,context96,endCap}=require('./centre96.cjs');

function pop(mask){
  let count=0;
  for(;mask;mask&=mask-1)count++;
  return count;
}
function free(word,width){
  for(let d=1n;3n*d<BigInt(width);d++){
    if(word&(word>>d)&(word>>(2n*d))&(word>>(3n*d)))return false;
  }
  return true;
}
function directCapacity(tail){
  const n=17,limit=1<<n,table=new Uint8Array(limit),fixed=BigInt(tail)<<17n;
  for(let mask=1;mask<limit;mask++){
    if(free(fixed|BigInt(mask),23))table[mask]=pop(mask);
  }
  for(let bit=1;bit<limit;bit*=2){
    for(let mask=0;mask<limit;mask++)if(mask&bit)
      table[mask]=Math.max(table[mask],table[mask^bit]);
  }
  return table;
}
function checkPositive(){
  const {makeContext}=require('./opposite.cjs');
  const {speedWord,fastStats}=require('./fast-opposite.cjs');
  const internalCapacity=makeContext().capacity;
  const base=8524671536910373217560025655n,lo45=(1n<<45n)-1n,near22=(1n<<22n)-1n,far17=(1n<<17n)-1n;
  let reversed=0n;
  for(let i=0n;i<93n;i++)if(base&(1n<<i))reversed|=1n<<(92n-i);
  const trials=[];
  for(const raw of [base,reversed])for(let shift=0n;shift<=3n;shift++){
    const board=raw<<shift,w=Number(board&lo45),centre=Number((board>>45n)&63n);
    const near=Number((board>>51n)&near22),far=Number((board>>73n)&far17),tail=Number(board>>90n);
    if(!free(board,96))throw Error('invalid positive control');
    let seen=false;
    const ctx=context96(centre,tail,internalCapacity);
    speedWord(w,pop(near)+pop(far),ctx,fastStats(),undefined,(left,n,available,need)=>{
      if(left===w&&n===near&&(available&far)===far&&need===pop(far))seen=true;
    });
    if(!seen)throw Error('search lost positive control '+board);
    trials.push(String(board));
  }
  return trials;
}
function checkHighHalves(){
  const {enumerateMode,halfRows}=require('./enumerate.cjs');
  const parityCapacities=[[22,13],[22,14],[23,14],[23,15]].map(([width,count])=>[width,count,halfRows(width,count).length]);
  if(!parityCapacities[0][2]||parityCapacities[1][2]||!parityCapacities[2][2]||parityCapacities[3][2])throw Error('parity capacity mismatch');
  const {halves51}=require('./centre96.cjs');
  const heads=new Set(boundaryPatterns().map(row=>row[0]));
  const centres=Array.from({length:64},(_,i)=>i).filter(i=>free(BigInt(i),6));
  const counts=[],tested=[];
  for(let size=23;size<=27;size++){
    const original=[];
    for(let even=Math.max(0,size-13);even<=Math.min(14,size);even++)
      enumerateMode(even,size-even,0,1,w=>original.push(w));
    counts.push([size,original.length]);
    if(size>24&&original.length)throw Error('45-site upper capacity failed');
    if(size===23&&original.length!==2892)throw Error('original catalogue size differs');
    if(size>24)continue;
    let total=0;
    for(const centre of centres){
      const fixed=BigInt(centre)<<45n;
      const expected=original.filter(w=>heads.has(w%64)&&free(BigInt(w)|fixed,51)).sort((a,b)=>a-b);
      const actual=[];halves51(centre,size,w=>actual.push(w));actual.sort((a,b)=>a-b);
      if(expected.length!==actual.length||expected.some((w,i)=>w!==actual[i]))throw Error('conditioned high half mismatch '+[size,centre]);
      total+=actual.length;
    }
    tested.push([size,centres.length,total]);
  }
  return {unconditioned:counts,conditioned:tested,parityCapacities};
}
function check(){
  const tails=[...new Set(boundaryPatterns().map(row=>row[1]))];
  const centres=Array.from({length:64},(_,i)=>i).filter(i=>free(BigInt(i),6));
  const aps=[];
  for(let d=1;3*d<96;d++)for(let i=0;i+3*d<96;i++){
    aps.push([i,i+d,i+2*d,i+3*d].reduce((sum,j)=>sum|(1n<<BigInt(j)),0n));
  }
  const low=(1n<<45n)-1n, near=(1n<<22n)-1n, far=(1n<<17n)-1n;
  let seed=1729,capacityTests=0,geometryTests=0,freeBoards=0;
  function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
  for(const tail of tails){
    const cap=endCap(tail),ind=directCapacity(tail);
    for(let i=0;i<cap.length;i++){
      if(cap[i]!==ind[i])throw Error('far capacity '+[tail,i]);
      capacityTests++;
    }
    for(const centre of centres){
      const ctx=context96(centre,tail,null,cap);
      const fixed=BigInt(centre)<<45n|BigInt(tail)<<90n;
      function verify(test){
        const w=test&low, x=Number(w), n=Number((test>>51n)&near), f=Number((test>>73n)&far);
        const l=x%2**22,h=Math.floor(x/2**22), allowed=ctx.baseFar(x);
        const literal=free(w|BigInt(centre)<<45n,51)&&allowed>=0&&(allowed&f)===f
          &&ind[f]===pop(f)&&!ctx.rules.some(([a,b,c,d])=>(a&l)===a&&(b&h)===b&&(c&n)===c&&(d&f)===d);
        const board=fixed|w|(BigInt(n)<<51n)|(BigInt(f)<<73n);
        const physical=free(board,96);
        if(literal!==physical)throw Error('clause mismatch '+[centre,tail,board]);
        geometryTests++;if(physical)freeBoards++;
      }
      verify(0n);for(const ap of aps)verify(ap);
      for(let k=0;k<80;k++){
        let word=0n;
        for(let i=0;i<96;i++)if((rand()>>>24)<5+(k%6)*16)word|=1n<<BigInt(i);
        verify(word);
      }
    }
  }
  return {centres:centres.length,tails:tails.length,physicalAPs:aps.length,capacityTests,geometryTests,freeBoards,positiveControls:checkPositive(),highHalves:checkHighHalves()};
}
module.exports={check};
if(require.main===module)console.log(JSON.stringify(check()));
