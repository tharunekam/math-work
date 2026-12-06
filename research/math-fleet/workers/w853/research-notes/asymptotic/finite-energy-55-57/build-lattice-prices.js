const fs=require("fs");
for(const [name,output] of [["raw-variance-assignment","lattice-raw-price"],["joint-capacity-second","lattice-joint-price"]]){
 let s=fs.readFileSync(name+".js","utf8");
 const init='function pricesForVariance(n,qlo,qhi,breaks=[0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,70]){';
 const radius='const dmax=Math.floor(n*Math.sqrt(qhi/100000))+2;if(100000n*BigInt(dmax)**2n<N*N*BigInt(qhi))throw Error("energy radius");';
 if(!s.includes(init)||!s.includes(radius)||!s.includes('up(100000n*sup,N*N*BigInt(qlo))'))throw Error(name);
 s=s.replace(init,'function pricesForVariance(n,L,breaks=Array.from({length:71},(_,j)=>j)){if(!Number.isSafeInteger(L)||L<=0||L%2)throw Error("energy");');
 s=s.replace(radius,'let dmax=0;while((dmax+1)*(dmax+2)<=L)dmax++;');
 s=s.replace('up(100000n*sup,N*N*BigInt(qlo))','up(sup,BigInt(L))').replace('return {n,qlo,qhi,breaks','return {n,L,breaks');
 const extension=`if(L<=100){const ts=[-64000,-32000,-16000,-8000,-6000,-4000,-2500,-1500,-1000,-500,0,250,500,750,1000,1500,2000,2500,3000,4000,5000,6500,8000,12000,16000,24000,32000,64000,128000];
 const table=require("./exact-energy-path").maximize(n,L,ts.map(t=>(d,k)=>-2n*a[d]*BigInt(k-d)+up(BigInt(t)*(t>=0?w3[d]:w2[d]),1000n)*BigInt((k-d)**2))).best;
 for(let j=1;j<breaks.length;j++)for(let i=0;i<ts.length;i++){const t=ts[i],v=BigInt(t*(t>=0?breaks[j-1]:breaks[j])*10)-up(table[i],BigInt(L));if(v>best[j])best[j]=v;}}\n `;s=s.replace("return {n,L,breaks",extension+"return {n,L,breaks");
fs.writeFileSync(output+".js",s);
}
