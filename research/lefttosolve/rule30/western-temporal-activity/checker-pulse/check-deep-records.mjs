// Compute the first spatial lag that distinguishes M_(2^v) from the origin.
// Little-endian 96-bit registers are sufficient only when the reported lag is below 96.
// Each masked step is exact because xor, and, left shifts never carry information downwards.
function run(maxV){
  let e0=3,e1=0,e2=0,c0=1,c1=0,c2=0;
  let v=1, next=2;
  const rows=[];
  for(let j=0;j<2**maxV;j+=2){
    // At even j the helper is (~(C<<1)) & (E<<2).
    let y0=c0^(~(c0<<1)&(e0<<2));
    let y1=c1^(~((c1<<1)|(c0>>>31))&((e1<<2)|(e0>>>30)));
    let y2=c2^(~((c2<<1)|(c1>>>31))&((e2<<2)|(e1>>>30)));
    // At j+1 use freshly computed Y as C, previous C as E.
    let z0=y0^((y0<<1)&~(c0<<2));
    let z1=y1^(((y1<<1)|(y0>>>31))&~((c1<<2)|(c0>>>30)));
    let z2=y2^(((y2<<1)|(y1>>>31))&~((c2<<2)|(c1>>>30)));
    e0=y0;e1=y1;e2=y2;c0=z0;c1=z1;c2=z2;
    if(j+2===next){
      const words=[c0^1,c1,c2];
      const k=words.findIndex(x=>x!==0);
      if(k===-1)throw Error('record exceeds the 96-bit check at '+next);
      let low=words[k]|0,lag=32*k+31-Math.clz32((low&-low)>>>0);
      rows.push({v,p:next,lag,west_hex:[c2,c1,c0].map(x=>(x>>>0).toString(16).padStart(8,'0')).join('')});
      next*=2;v++;
    }
  }
  return rows;
}
const rows=run(29);
const first=[1,2,4,5,7,10,11,13,16,17,19,23,24,29,31,32,36,37];
if(!first.every((x,i)=>rows[i].lag===x))throw Error('independent diagonal census mismatch');
console.log(JSON.stringify(rows,null,2));
