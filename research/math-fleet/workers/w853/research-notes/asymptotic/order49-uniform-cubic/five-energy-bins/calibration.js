function checkAntidiagonal(sample){
const n=49n,u=10n**12n,c=sample.scale.map(BigInt),base=n*n*u*u,w=Array(48).fill(0n);
if(c.length!==49||sample.z.centeredMatrixOperatorError!=='2e-11'||sample.f.some((x,i)=>i!==x))throw Error('natural input');
for(let i=0;i<24;i++)w[47-2*i]=2n*c[i]**2n;
const z=w.reduce((v,t,i)=>v+t*BigInt(i+1),0n),sum=w.reduce((v,x)=>v+x,0n),sq=w.reduce((v,x)=>v+(48n*x-sum)**2n,0n),g=c.reduce((z,x,i)=>z+(x*x*BigInt(Math.abs(48-2*i)+7))**2n,0n);
if(z*(u-20n)*100000n<131444n*base*u||sq*(u-20n)**2n*10n**12n>12557n**2n*48n**2n*base**2n*u**2n||g*(u+20n)**2n*10n**6n>267n**2n*base**2n*u**2n)throw Error('natural anti inputs');
return {naturalMassLower:'1.31444',coefficientDeviationNormUpper:'.012557',weightedDiagonalDirectionUpper:'.267'};
}module.exports={checkAntidiagonal};