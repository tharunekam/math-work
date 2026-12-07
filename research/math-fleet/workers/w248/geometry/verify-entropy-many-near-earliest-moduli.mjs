function entropyDyadicSupply(){
 const base=100000n,S=10n**15n,M=17,ceil=(a,b)=>(a+b-1n)/b;const cache=new Map();
 function series(a,b){if(a===0n)return [0n,0n];let v=a,w=b,lo=0n,hi=0n;for(let j=0;j<M;j++){const den=BigInt(2*j+1)*w;lo+=2n*S*v/den;hi+=ceil(2n*S*v,den);v*=a*a;w*=b*b;}hi+=ceil(2n*S*v*b*b,BigInt(2*M+1)*w*(b*b-a*a));return [lo,hi];}
 const lg2=series(1n,3n);
 function logs(a,b){const key=a+','+b;if(cache.has(key))return cache.get(key);let k=0n;while(a>=2n*b){k++;b*=2n;}const v=series(a-b,a+b).map((c,i)=>c+k*lg2[i]);cache.set(key,v);return v;}
 if(3605551275n**2n>=13n*10n**18n)throw Error('square root lower bound');const alphaLo=logs(6605551275n,2000000000n)[0]/4n;
 const rows=[
 [[30,5000,91000,3900,70,0],670600,155000],
 [[500,13000,76000,10000,500,0],672600,322000],
 [[1510,38954,46690,11668,1122,56],675747,500002],
 [[7200,37300,40100,13280,1960,160],680000,603000],
 [[12500,35600,34000,14100,3300,500],685000,681000],
 [[19000,33100,27800,14000,4850,1250],690000,754000],
 [[24500,31000,24500,13000,5100,1900],694000,794000],
 [[30000,28000,21000,12500,6000,2500],699000,827000]
 ];
 return rows.map(([ints,c,e])=>{const w=ints.map(BigInt);if(w.reduce((a,b)=>a+b,0n)!==base)throw Error('probability');const D=w.reduce((acc,x,i)=>acc+x*BigInt(i+2),0n),H=w.reduce((acc,x)=>acc+(x?x*logs(base,x)[0]:0n),0n);
 function g(d,side){let v=0n;function walk(i,a,b,prob){if(i===d){for(let k=0;k<w.length;k++)if(w[k])v+=prob*w[k]*logs(BigInt(k+1)*b+a,b)[side];return;}for(let k=0;k<w.length;k++)if(w[k])walk(i+1,b,BigInt(k+1)*b+a,prob*w[k]);}walk(0,0n,1n,1n);return v;}
 const h=H/D,ml=g(4,0)/(base**4n*D),mu=ceil(g(5,1),base**5n*D);
 if(BigInt(c)*alphaLo*ml<=100000n*S*(alphaLo+ml))throw Error('cost '+c);
 if(h*1000000n<=2n*BigInt(e)*mu)throw Error('entropy '+e);
 return {numerators:ints,letterCostNumerator:String(D),logAlphaLowerScaled:String(alphaLo),entropyPerLetterLowerScaled:String(h),normPerLetterIntervalScaled:[String(ml),String(mu)],scale:String(S),radiusCoefficientPer100000:c,guaranteedModulusExponentPerMillion:e};
 });
}
console.log(JSON.stringify(entropyDyadicSupply(),null,2));
