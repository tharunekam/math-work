// Exact floors floor((sqrt(2)-1)*v) from integer square roots, with no floating-point estimates.
function isqrt(x){if(x<2n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){const z=(y+x/y)>>1n;if(z>=y)return y;y=z;}}
const floorRate=v=>isqrt(2n*v*v)-v;
let trials=0,overlaps=0,active=0,rows=0,max=0n;
for(let schedule=0;schedule<4;schedule++){
  const V=[0n];let seed=46167;
  for(let k=0;k<700;k++){seed=(seed*48271)%2147483647;V.push(V[k]+BigInt(k+1+[0,1,k%2,seed%2][schedule]));}
  const L=V.map(v=>{const f=floorRate(v);return f>=1n?f-1n:0n}),D=V.map(v=>{const f=floorRate(v);return f>=8n?f-8n:0n});
  for(let k=257;k<700;k++){
    if(L[k]!==D[k]+7n || D[k+1]-D[k]<96n || V[k+1]>3n*L[k])throw Error('height');
    for(let s=257;s<=k;s++){
      trials++;if(V[s]+1n>L[k]+L[s])continue;overlaps++;
      if(2n*(L[k]+L[s])>V[k]+D[k])throw Error('one-bit collision exponent');
      if(1n+L[k]+L[s]>=2n*L[k-1])throw Error('large owner');
      if(V[k]>V[s]+L[k])continue;active++;
      if(L[k]>3n*L[s-1])throw Error('weight');
      const ratio=10000n*L[k]/L[s-1]; if(ratio>max)max=ratio;
    }
    rows++;
  }
}
console.log(JSON.stringify({schedules:4,height_pairs:trials,overlaps,nonempty_compatible:active,large_heights:rows,max_weight_ratio_times_10000:String(max)}));