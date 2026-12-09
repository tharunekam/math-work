// Directed enclosure; recurrence inherited from 5cca1f426884c9e957e348527b6f29e9f1dec61c. Failed rows, if any, retained.
function verify(){
 const S=10n**18n,K=120000n,J=400000n,N=Number(6n*K);
 const ceil=(n,d)=>(n+d-1n)/d,mx=(a,b)=>a>b?a:b,mn=(a,b)=>a<b?a:b;
 const EL=1781060000000000000n,EU=1781090000000000000n;
 if(!(EL<=1781063512635440606n&&EU>=1781081323359798414n))throw Error("gamma interval");
 const FL=Array(N+1).fill(0n),FU=FL.slice(),fL=FL.slice(),fU=FL.slice(),HL=FL.slice(),HU=FL.slice();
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
 }
 const D=10000n,B=9999n,eta=S/100000n;
 const rows=[[7062n,7060n,1360n,7039n,6805n],[7062n,7060n,1380n,7028n,6805n],[7083n,7081n,1500n,6978n,6829n],[7165n,7163n,1700n,6954n,6926n],[7063n,7061n,1410n,7012n,6808n]];
 return rows.map(([theta,A,a,b,c])=>{
   if(!(A+1n<theta&&0n<a&&a<c&&c<A&&c<b&&b<B&&4n*b>20001n))throw Error("levels");
   let I1=0n,I2=0n;const first=a*J/D,split=c*J/D,last=b*J/D;
   if(first*D!==a*J||split*D!==c*J||last*D!==b*J)throw Error("mesh");
   for(let j=first;j<last;j++){
      const wn=last-j,wd=j*last,k=Number(((j<split?A:B)*J-(j+1n)*D)*K/(a*J));
      if(k<=0||k>N)throw Error("grid");
      if(j<split)I1+=ceil(wn*FU[k],wd);
      else I2+=ceil(wn*8n*EU*D*S,wd*a*HL[k]);
   }
   const f=fL[Number(A*K/a)],W=(f-eta)*(4n*b-20001n)/b-I1-I2-eta;
   return {EH:String(theta),A:String(A),a:String(a),b:String(b),c:String(c),denominator:String(D),eta_scaled:String(eta),scale:String(S),K:String(K),J:String(J),f_lower_scaled:String(f),I1_upper_scaled:String(I1),I2_upper_scaled:String(I2),weighted_margin_lower_scaled:String(W),pass:W>0n};
 });
}
console.log(JSON.stringify(verify(), null, 2));
