// Exact H2MiddleChain.state recomputation; the original modular checkpoints are by @tushargupta-hy.
import fs from 'node:fs';
function solveMiddle(z) {
  const {x,y,re,rows,modulus}=z, maxA=rows.at(-1)[0];
  const pop = input => {
    let n=input-((input>>>1)&0x55555555);
    n=(n&0x33333333)+((n>>>2)&0x33333333);
    return Math.imul((n+(n>>>4))&0x0f0f0f0f,0x01010101)>>>24;
  };
  const mu=new Int8Array(y+1).fill(1), least=new Uint16Array(y+1).fill(y+1),ps=[];
  for(let p=2;p<=y;p++){
    if(least[p]!==y+1)continue;
    ps.push(p);
    for(let d=p;d<=y;d+=p){mu[d]*=-1;if(least[d]>p)least[d]=p;}
    for(let d=p*p;d<=y;d+=p*p)mu[d]=0;
  }
  const alive=new Uint32Array(Math.ceil(maxA/32)).fill(0xffffffff);
  const index=new Uint32Array(Math.ceil(maxA/256)+1);
  const sums=rows.map(()=>0), byPrime=[];
  for(const r of ps){
    if(r===2)continue;
    if(r>=re)break;
    const limit=Math.min(maxA,Math.floor((Math.floor(x/(r*(r+1)))+1)/2));
    if(r>=17){
      const bits=[],signs=[];let total=0;
      for(let d=y;d>Math.floor(y/r);d--)if(mu[d] && least[d]>r){
        const t=Math.floor((Math.floor(x/(r*d))+1)/2);
        if(t>maxA || t>limit)throw Error("range invariant");
        bits.push(t);signs.push(mu[d]);total+=mu[d];
      }
      if(bits.length){
        const top=bits.at(-1);
        let seen=0;
        for(let w=0;w<Math.ceil(top/32);w++){
          if(!(w&7))index[w>>>3]=seen;
          seen+=pop(alive[w]);
        }
        if(top%256===0)index[top>>>8]=seen;
        function rank(n){
          let w=n>>>5,v=index[n>>>8];
          for(let j=w&~7;j<w;j++)v+=pop(alive[j]);
          return v+pop(alive[w]&~(-1<<(n&31)));
        }
        let j=0,weighted=0,sign=0;
        for(let k=0;k<rows.length;k++){
          const A=rows[k][0];
          while(j<bits.length && bits[j]<=A){
            weighted+=signs[j]*rank(bits[j]);sign+=signs[j++];
          }
          sums[k]+=weighted+(sign===total?0:(total-sign)*rank(A));
        }
        byPrime.push([r,bits.length,weighted]);
      }
    }
    for(let n=r>>>1;n<limit;n+=r)alive[n>>>5]&=~(1<<(n&31));
  }
  for(let i=0;i<rows.length;i++){
    if(((sums[i]%modulus)+modulus)%modulus!==rows[i][1])throw Error("donor middle residue mismatch "+JSON.stringify([rows[i],sums[i]]));
  }
  return {x,y,re,original_modulus:modulus,states:rows.map((v,i)=>[v[0],sums[i]]),prime_contributions:byPrime,exact_middle:sums.at(-1)};
}
const inputs=JSON.parse(fs.readFileSync(new URL('./middle-input.json',import.meta.url),'utf8'));
console.log(JSON.stringify(inputs.map(solveMiddle)));
