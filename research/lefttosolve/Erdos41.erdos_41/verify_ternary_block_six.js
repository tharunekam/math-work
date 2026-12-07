'use strict';
const blockFive=[561,273,218,365,254,273,296,384,296,272,272,290,344,242,264,396];
const blockSix=[344,143,103,199,113,143,156,200,130,139,144,141,184,123,138,219,165,126,121,159,152,129,132,156,189,142,130,134,170,110,129,237];

function certificate(m,half){
  const raw=half.concat(half.slice().reverse());
  const weights=raw.map(BigInt), den=weights.reduce((a,b)=>a+b,0n);
  const coords=raw.map((_,index)=>{
    let val=0;
    for(let j=0;j<m;++j)if(index&(1<<(m-1-j)))val+=3**j;
    return val;
  });
  const M=(3**m-1)/2;
  function multiply(f,g){
    const r=Array(f.length+g.length-1).fill(0n);
    for(let a=0;a<f.length;++a)if(f[a])for(let b=0;b<g.length;++b)if(g[b])r[a+b]+=f[a]*g[b];
    return r;
  }
  const one=Array(M+1).fill(0n);
  coords.forEach((x,i)=>{one[x]=weights[i];});
  const two=multiply(one,one),three=multiply(two,one);
  const E=three.reduce((acc,v)=>acc+v*v,0n);
  const C=coords.map(t=>two.reduce((acc,v,i)=>acc+v*three[i+t],0n));
  const minimum=C.reduce((a,b)=>a<b?a:b);
  const H=3n**BigInt(m), lower=H*minimum**6n, divisor=E**5n, upper=H*E;
  if(m<6&&upper>=den**6n)throw Error('missing small-block obstruction');
  if(m===6&&1000n*lower<=1017n*divisor)throw Error('six-block gain below 1.017');
  return {m,weights:half,den:String(den),energy:String(E),minimum:String(minimum),
    uniformUpperNumerator:String(upper),uniformUpperDenominator:String(den**6n),
    holderLowerNumerator:String(lower),holderLowerDenominator:String(divisor)};
}
function verify(){return {command:'node verify_ternary_block_six.js',method:'direct integer polynomial convolution, independent of Kronecker certificate',
  cases:[1,2,3,4,5,6].map(m=>certificate(m,m===6?blockSix:m===5?blockFive:Array(2**(m-1)).fill(1)))};}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');

