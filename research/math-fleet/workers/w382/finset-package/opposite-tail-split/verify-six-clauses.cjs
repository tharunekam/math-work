'use strict';
const {context93}=require('./six-ends93.cjs');
function verifyClauses(){
 const mask=(1n<<45n)-1n,nearMask=(1n<<22n)-1n,farMask=(1n<<20n)-1n;
 function free(w,width){for(let d=1n;3n*d<BigInt(width);d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))return false;return true;}
 let count=0,clear=0;
 for(let mid=0;mid<8;mid++){
  const ctx=context93(mid,null),base=7n|(BigInt(mid)<<45n)|(7n<<90n);
  function test(w){
   const l=Number(w&mask),lo=l%(1<<22),hi=Math.floor(l/(1<<22)),n=Number((w>>48n)&nearMask),f=Number((w>>70n)&farMask);
   const allowed=ctx.baseFar(l);
   const reduced=free(BigInt(l),45)&&free(BigInt(f),20)&&allowed>=0&&(f&allowed)===f&&
    !ctx.rules.some(([a,b,c,d])=>(lo&a)===a&&(hi&b)===b&&(n&c)===c&&(f&d)===d);
   if(reduced!==free(w,93))throw Error('clause mismatch '+[mid,w]);count++;if(reduced)clear++;
  }
  test(base);
  for(let d=1;3*d<93;d++)for(let a=0;a+3*d<93;a++){
   let w=base;for(let j=0;j<4;j++){const x=a+j*d;if(x<45||x>=48||mid&(1<<(x-45)))w|=1n<<BigInt(x);}test(w);
  }
  let seed=1234567+mid;
  for(let t=0;t<512;t++){
   let w=base;for(let i=3;i<90;i++){seed=(Math.imul(seed,1664525)+1013904223)>>>0;if(i>=45&&i<48)continue;
    if((seed>>>28)<1+t%4)w|=1n<<BigInt(i);}test(w);
  }
 }
 if(count!==15264||clear!==2175)throw Error('fixture count');return {fixtures:count,free:clear};
}
module.exports={verifyClauses};
if(require.main===module)console.log(JSON.stringify(verifyClauses()));
