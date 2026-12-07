function verifyWeightedRunBounds(theta,rho,logNumerator,logDenominator){
 theta=BigInt(theta);rho=BigInt(rho);const p=BigInt(logNumerator),q=BigInt(logDenominator),unit=10n**14n,den=2n*unit,scale=10n**15n;
 const ceil=(a,b)=>(a+b-1n)/b;function rootCeil(v){let l=0n,h=1n;while(h*h<v)h*=2n;while(h>l+1n){const w=(h+l)/2n;if(w*w>=v)h=w;else l=w;}return h;}
 let total=0n;const terms=[];for(let k=1n;k<=16n;k++){const a=k*unit+rootCeil((k*k+4n)*unit*unit),z=ceil(scale*a**theta,den**theta*rho**(k+1n));terms.push(z.toString());total+=z;}
 if(2n*19n**theta>=18n**theta*rho)throw Error("tail ratio");const tail=ceil(2n*scale*18n**theta,rho**18n);total+=tail;if(total>=scale)throw Error("weight mass exceeds one");
 const M=110n;let factorial=1n;for(let i=1n;i<=M;i++)factorial*=i;let part=0n,fi=1n;for(let i=0n;i<=M;i++){if(i)fi*=i;part+=p**i*q**(M-i)*(factorial/fi);}if(part<=rho*q**M*factorial)throw Error("log upper bound not proved");
 return {theta:String(theta),rho:String(rho),logBound:[String(p),String(q)],scaledWeightUpper:String(total),scale:String(scale),scaledFiniteTerms:terms,scaledTailUpper:String(tail)};
}
const reports=[verifyWeightedRunBounds(42,322320,1268331,100000),verifyWeightedRunBounds(91,679500000000,2724465,100000)];
const test=[[42,1268331,60000,2220],[91,2724465,67000,50],[91,2724465,67100,20],[91,2724465,67160,2],[91,2724465,67169,0]];
for(const [tt,b,c,s] of test){const t=BigInt(tt);if(BigInt(c)*BigInt(b)+(t-2n)*BigInt(s)*100000n >= (1n+2n*t)*1000000000n)throw Error("claimed rational exponent margin");}
console.log(JSON.stringify(reports,null,2));
