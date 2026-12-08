function verify(){
 const S=10n**18n,K=80000n,J=400000n,N=Number(6n*K);
 const ceil=(n,d)=>(n+d-1n)/d, mx=(a,b)=>a>b?a:b,mn=(a,b)=>a<b?a:b;
 const EL=1781060000000000000n,EU=1781090000000000000n;
 // From the previous exact enclosure (pinned receipt 1f53bd22).
 if(!(EL<=1781063512635440606n&&EU>=1781081323359798414n))throw Error("gamma interval");
 const FL=Array(N+1).fill(0n),FU=FL.slice(),fL=FL.slice(),fU=FL.slice(),HL=FL.slice(),HU=FL.slice(),SU=FL.slice();
 let RL=S,RU=S;
 for(let n=1;n<=N;n++){
   const i=BigInt(n),k=Number(K);
   if(i<=3n*K){FL[n]=2n*EL*K/i;FU[n]=ceil(2n*EU*K,i)}
   else{FL[n]=((i-1n)*FL[n-1]+fL[n-1-k])/i;FU[n]=ceil((i-1n)*FU[n-1]+fU[n-1-k],i)}
   if(i>2n*K){fL[n]=((i-1n)*fL[n-1]+FL[n-k])/i;fU[n]=ceil((i-1n)*fU[n-1]+FU[n-1-k],i)}
   FL[n]=mx(FL[n],S);fU[n]=mn(fU[n],S);
   if(n>1){FU[n]=mn(FU[n],FU[n-1]);fL[n]=mx(fL[n],fL[n-1])}
   if(FL[n]>FU[n]||fL[n]>fU[n])throw Error("linear enclosure");
   if(i>2n*K){const den=(i-1n)**2n*i*i,num=K*K*(2n*i-1n);RL-=ceil(num*HU[n-2*k],den);RU-=num*HL[n-1-2*k]/den}
   HL[n]=RL*i*i/(K*K);HU[n]=ceil(RU*i*i,K*K);
   if(!(0n<HL[n]&&HL[n]<=HU[n]))throw Error("Dickman enclosure");
   SU[n]=ceil(ceil(8n*EU*EU,S)*S,HL[n]);if(n>1)SU[n]=mn(SU[n],SU[n-1]);
 }
 const rows=[[1044n,5948n,4473n],[1045n,5947n,4472n],[1046n,5946n,4471n]],D=10000n,A=4998n,B=9999n,eta=S/10000n;
 return rows.map(([a,b,c])=>{
   if(!(0n<a&&a<c&&c<A&&c<b&&b<B))throw Error("levels");
   let I1=0n,I2=0n;const first=a*J/D,split=c*J/D,last=b*J/D;
   if(first*D!==a*J||split*D!==c*J||last*D!==b*J)throw Error("mesh");
   const ratio=ceil(D*S*S,a*EL);
   for(let j=first;j<last;j++){
      const wn=last-j,wd=j*last, k=Number(((j<split?A:B)*J-(j+1n)*D)*K/(a*J));
      if(k<=0||k>N)throw Error("grid");
      if(j<split)I1+=ceil(wn*FU[k],wd);
      else I2+=ceil(wn*SU[k]*ratio,wd*S);
   }
   const f=fL[Number(A*K/a)],W=(f-eta)*(5n*b-20001n)/b-I1-I2-eta;
   return {a:`${a}/${D}`,b:`${b}/${D}`,c:`${c}/${D}`,eta_scaled:String(eta),scale:String(S),K:String(K),J:String(J),f_lower_scaled:String(f),I1_upper_scaled:String(I1),I2_upper_scaled:String(I2),weighted_margin_lower_scaled:String(W),pass:W>0n};
 });
}
console.log(JSON.stringify(verify(), null, 2));
