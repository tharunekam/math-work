"use strict";

function choose(n, j) {
  let v = 1n;
  for (let h=1; h<=j; ++h) v = v*(BigInt(n)-BigInt(h-1))/BigInt(h);
  return v;
}
function parity(n) { return BigInt((n%2+2)%2); }
function interpolant(n,j) {
  let z=0n;
  for(let h=1;h<=j;++h) z += (h%2?1n:-1n)*(1n<<BigInt(h-1))*choose(n,h);
  return z;
}
function pop(x) { let z=0; while(x){z+=x&1;x>>>=1;} return z; }
function assert(t) { if(!t) throw Error("certificate mismatch"); }

function main() {
  let congruences=0,exactInterval=0,shiftedBasis=0;
  for (let j=1;j<=32;++j) for(let n=-128;n<=128;++n) {
    const val=interpolant(n,j);
    assert((val-parity(n))%(1n<<BigInt(j))===0n); ++congruences;
    if(n>=0&&n<=j){assert(val===parity(n));++exactInterval;}
  }
  for(let left=0;left<=15;++left) for(let z=0;z<=32;++z) for(let h=0;h<=12;++h) {
    let sum=0n;
    for(let k=0;k<=h;++k) sum+=choose(-left,h-k)*choose(z,k);
    assert(sum===choose(z-left,h));++shiftedBasis;
  }
  const dim=4,size=1<<dim, hist=Array(dim+1).fill(0);
  let directed=0,symmetric=0,guaranteed=0,strictlyImproved=0,wrong=0;
  const left=1,deg=2;
  function evaluate(x,y,a,b){
    const w=pop((x^a)&(y^b));
    let t=interpolant(w-left,deg);
    if((left+pop(x&b)+pop(a&y)+pop(a&b))%2) t=1n-t;
    return [w,t];
  }
  for(let x=0;x<size;++x)for(let y=0;y<size;++y){
    const ph=Array(dim+1).fill(0),bit=parity(pop(x&y));
    for(let a=0;a<size;++a)for(let b=0;b<size;++b){
      const [w,m]=evaluate(x,y,a,b),[v,n]=evaluate(y,x,a,b);
      ++ph[w]; ++hist[w]; ++directed;
      assert((m-bit)%4n===0n);
      assert((m+n)%2n===0n);
      const avg=(m+n)/2n;
      assert((avg-bit)%2n===0n); ++symmetric;
      if(w>=left&&w<=left+deg&&v>=left&&v<=left+deg){
        assert(avg===bit);++guaranteed;
      } else if(avg===bit) ++strictlyImproved;
      if(avg!==bit) ++wrong;
    }
    for(let w=0;w<=dim;++w) assert(BigInt(ph[w])===choose(dim,w)*3n**BigInt(dim-w));
  }
  return {integerCongruences:congruences,exactIntervalValues:exactInterval,
    translatedVandermonde:shiftedBasis,labelDimension:dim,directedShifts:directed,
    symmetricHalves:symmetric,weightHistogram:hist,guaranteedCorrect:guaranteed,
    additionalCorrect:strictlyImproved,integerErrors:wrong};
}
console.log(JSON.stringify(main(),null,2));
