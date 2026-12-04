function outerCoreHalves(nums) {
 const nb=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136];
 const D=nums.reduce((a,b)=>a+BigInt(b),0n), n=nums.map(BigInt);let best=null,witness=null,count=0;
 const mass=m=>n.reduce((s,x,i)=>s+(((m>>>i)&1)?x:0n),0n);
 for(const shore of [38144,27136])for(let c=0;c<256;c++){
 const I=shore|c,mi=mass(I),r=D-2n*mi;if(r<0n)continue;
 for(let j=0;j<8;j++){if((c>>>j)&1||r>2n*n[j])continue;count++;
 const s=n.map((x,i)=>((I>>>i)&1)?2n*x:i===j?r:0n);
 let q=0n;for(let u=0;u<16;u++)for(let v=u+1;v<16;v++)if((nb[u]>>>v)&1)q+=2n*s[u]*s[v];
 if(best===null||q<best){best=q;witness={I,j,residual_numerator:r.toString()};}
 }
 }
 return {denominator:(4n*D*D).toString(),minimum_numerator:best?.toString(),witness,feasible:count,sparse:best!==null&&25n*best<=4n*D*D};
}