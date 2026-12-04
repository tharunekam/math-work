function compute(){
 const assert=x=>{if(!x)throw Error("check failed")};
 const abs=x=>x<0n?-x:x;
 const prod=xs=>xs.reduce((x,y)=>x*y,1n);
 const choose=(n,k)=>{let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v};
 const bits=x=>{let a=0;while(x){a+=x&1;x>>=1}return a};
 let bonf=0;for(let R=0;R<=40;R++)for(let h=0;h<14;h+=2)for(const d of [8n,2n,32n]){
 let trunc=0n;for(let q=0;q<=Math.min(R,h);q++)trunc+=(-1n)**BigInt(q)*choose(R,q)*d**BigInt(R-q);
 assert((d-1n)**BigInt(R)<=trunc);bonf++}
 let cases=0,subsets=0,pointwise=0;
 for(const A of [1,6,16,35,360360])for(const B of [-23,0,117])for(const X of [37,121,300])for(const J of [1,3,5]){
 const P=[7,11,13,17,19,23].filter(p=>p>2*J&&A%p!==0),N=P.length,Dall=prod(P.map(BigInt)),K=8n**BigInt(N),x=BigInt(X);
 let marks=[],actual=0n,trunc=0n;
 for(let i=1;i<=X;i++){let mask=0;for(let a=0;a<N;a++)for(let j=J+1;j<=2*J;j++)if((A*i+B-j)%P[a]===0)mask|=1<<a;
 marks.push(mask);const R=bits(mask);actual+=7n**BigInt(R)*8n**BigInt(N-R)*Dall;
 for(let q=0;q<=Math.min(R,4);q++)trunc+=(-1n)**BigInt(q)*choose(R,q)*8n**BigInt(N-q)*Dall;
 for(const L of [0,2,4]){if(R<=L)assert(8n**BigInt(L-R)>=7n**BigInt(L-R));pointwise++}}
 let main=0n,err=0n,tail=0n,independent=x*prod(P.map(p=>8n*BigInt(p)-BigInt(J)));
 for(let m=0;m<(1<<N);m++){const q=bits(m),D=prod(P.filter((_,i)=>m&(1<<i)).map(BigInt)),count=BigInt(marks.filter(s=>(s&m)===m).length),jq=BigInt(J)**BigInt(q),scale=8n**BigInt(N-q)*jq;
 assert(abs(count*D-x*jq)<=jq*D);subsets++;
 if(q<=4){main+=(-1n)**BigInt(q)*x*scale*(Dall/D);err+=scale*Dall}
 else tail+=x*scale*(Dall/D)}
 assert(actual<=trunc&&trunc<=main+err&&main+err<=independent+tail+err);cases++;
 }
 return `bonferroni=${bonf} cases=${cases} subset_counts=${subsets} indicator_checks=${pointwise}\n`;
}
console.log(compute().trimEnd());
