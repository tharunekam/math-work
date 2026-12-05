/** Reproduce the finite Boolean cube / coefficient-degree checks and exact budget table. */
function audit() {
  const choose=(n,k)=>{if(k>n)return 0n;let x=1n;for(let j=1;j<=k;j++)x=x*BigInt(n-j+1)/BigInt(j);return x};
  const budget=(d,t)=>{let b=0n;for(let j=0;j<d;j++)b+=BigInt(d-j)*choose(2*t,j);return b};
  const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
  let parityChecks=0;
  for(let n=1;n<=4;n++){
    const masks=Array.from({length:1<<n},(_,i)=>i).filter(i=>pop(i)<n);
    for(const mask of masks){
      let sum=0;for(let x=0;x<(1<<n);x++)sum^=Number((x&mask)===mask);
      if(sum!==0)throw Error("monomial parity");parityChecks++;
    }
    if(n<=3)for(let p=0;p<(1<<masks.length);p++){
      let sum=0;for(let x=0;x<(1<<n);x++){let f=0;for(let i=0;i<masks.length;i++)if((p>>i)&1)f^=Number((x&masks[i])===masks[i]);sum^=f}
      if(sum!==0)throw Error("polynomial parity");parityChecks++;
    }
  }
  // Exhaust all ANF monomials in 2m inputs for m=4, t=1 or 2,
  // and verify coefficient-degree bound after a fixed invertible basis change.
  let coefficientChecks=0;
  const m=4, basis=[3,5,9,8];
  const lin=bits=>basis.reduce((v,b,i)=>v^(((bits>>i)&1)?b:0),0);
  for(const t of [1,2]){
    const z=m-t, total=2*t+z;
    for(let mon=0;mon<(1<<(2*m));mon++){
      const D=pop(mon); if(D>4)continue;
      const table=new Uint8Array(1<<total);
      for(let x=0;x<table.length;x++){
        const a=lin((x&((1<<t)-1))|((x>>(2*t))<<t));
        const b=lin((x>>t)&((1<<t)-1));
        table[x]=Number(((a|(b<<m))&mon)===mon);
      }
      for(let bit=0;bit<total;bit++)for(let x=0;x<table.length;x++)if(x&(1<<bit))table[x]^=table[x^(1<<bit)];
      for(let x=0;x<table.length;x++)if(table[x]){const j=pop(x&((1<<(2*t))-1)),degree=pop(x>>(2*t));if(j+degree>D)throw Error("coefficient degree");coefficientChecks++}
    }
  }
  const rows=[];
  for(const power of [6,8,10,12,16,20,24,32,48,64,96,128,256,512,1024]){
    const m=1n<<BigInt(power), d=Math.floor(power/3),r=Math.ceil(power/2),b=budget(d,r-1);
    rows.push({log2_m:power,degree:d,target_dimension:r,budget:b.toString(),condition:m-BigInt(r-1)>b});
  }
  return {parityChecks,coefficientChecks,dimension_thresholds:rows,scope:"finite arithmetic and substitution audit only; not root verification"};
}
console.log(JSON.stringify(audit(),null,2));
