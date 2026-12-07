function exactMidpointSupply(){
 const w=[1510n,38954n,46690n,11668n,1122n,56n],Q=100000n,S=10n**15n,N=17;
 function atanhLower(a,b){let x=a,y=b,sum=0n;for(let i=0;i<N;i++){sum+=2n*S*x/(BigInt(2*i+1)*y);x*=a*a;y*=b*b;}return sum;}
 const log2=atanhLower(1n,3n);
 function logLower(a,b){if(a<b)throw Error('log argument below one');let p=0n;while(a>=2n*b){b*=2n;p++;}return p*log2+atanhLower(a-b,a+b);}
 const D=w.reduce((s,v,i)=>s+v*BigInt(i+2),0n);
 const entropy=w.reduce((s,v)=>s+v*logLower(Q,v),0n);
 let g=0n;function dfs(d,a,b,p){if(d===4){for(let i=0;i<w.length;i++)g+=p*w[i]*logLower(BigInt(i+1)*b+a,b);return;}for(let i=0;i<w.length;i++)dfs(d+1,b,BigInt(i+1)*b+a,p*w[i]);}
 dfs(0,0n,1n,1n);const h=entropy/D,mu=g/(Q**4n*D);
 if(34096n*h*1000000n<=1000060n*10000n*S||34096n*mu*1000000n<=1000020n*10000n*S)throw Error('claimed exponent lower bound failed');
 return {run_digits:[1,2,3,4,5,6],digit_weights:w.map(Number),denominator:Number(Q),marked_cost_numerator:Number(D),arithmetic_scale:String(S),entropy_per_letter_lower_scaled:String(h),log_norm_per_letter_lower_scaled:String(mu),halfword_cutoff_coefficient:'3.4096',exponents_lower_scaled:{number_of_typical_words:String(34096n*h/10000n),typical_norm:String(34096n*mu/10000n)}};
}
console.log(JSON.stringify(exactMidpointSupply(),null,2));
