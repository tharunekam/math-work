'use strict';

// Digit cap-E counts assignments of half-energy E. Coefficients at every
// partial mask are bounded by m!, so addition never carries between digits.
function histogram(m,cap) {
  let factorial=1n;
  for(let i=2n;i<=BigInt(m);i++)factorial*=i;
  const width=BigInt(factorial.toString(2).length), digit=(1n<<width)-1n;
  const bits=Array.from({length:m},(_,i)=>1n<<BigInt(i));
  const shifts=Array.from({length:cap+1},(_,i)=>width*BigInt(i));
  let layer=new Map([[(1n<<BigInt(m))-1n,1n<<shifts[cap]]]);
  const states=[1];
  for(let p=m;p>0;p--){
    const next=new Map();
    for(const [mask,packed] of layer){
      let count=0,sum=0;
      for(let j=m-1;j>=0;j--){
        if(!(mask&bits[j]))continue;
        const add=sum-count*j;
        if(add>cap)break;
        const coeff=packed>>shifts[add];
        if(!coeff)break;
        const key=mask^bits[j];
        next.set(key,(next.get(key)||0n)+coeff);
        count++;sum+=j;
      }
    }
    layer=next;states.push(layer.size);
  }
  const value=layer.get(0n);
  return {m,cap,states,counts:Array.from({length:cap+1},(_,i)=>String((value>>shifts[cap-i])&digit))};
}
function small(m) {
  const f=Array.from({length:m},(_,i)=>i),c=new Map();
  function go(i){
    if(i===m){
      let inv=0;
      for(let j=0;j<m;j++)for(let k=j+1;k<m;k++)inv+=Math.max(0,f[j]-f[k]);
      if(f.reduce((t,v,j)=>t+(v-j)**2,0)!==2*inv)throw Error('energy identity');
      c.set(inv,(c.get(inv)||0)+1);return;
    }
    for(let j=i;j<m;j++){[f[i],f[j]]=[f[j],f[i]];go(i+1);[f[i],f[j]]=[f[j],f[i]];}
  }
  go(0);
  const r=histogram(m,Math.max(...c.keys()));
  for(let i=0;i<r.counts.length;i++)if(r.counts[i]!==String(c.get(i)||0))throw Error('finite count');
  return {m,permutations:Array.from(c.values()).reduce((s,x)=>s+x,0)};
}
function run(){
  const smallOrders=[1,2,3,4,5,6,7,8,9].map(small);
  const cutoff=[162,174,184,196,206,220,232,244,258,270,284,298,312,326,342,358];
  const orders=cutoff.map((T,i)=>histogram(29+i,T/2-1));
  const order46=histogram(45,55);
  const required=['136658202824','317101391441','707382864366','1522618262612','3172346028252','6415253320222'];
  for(let i=0;i<required.length;i++)if(order46.counts[15+i]!==required[i])throw Error('terminal population');
  return {smallOrders,orders,order46};
}
module.exports={histogram,run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));
