// Correct the upper delayed f endpoint in F recurrence (f increasing).
// Replays previous rows and tests finer strict-reserve rows; no new distribution theorem.
function verify(){
 const S=10n**18n,K=120000n,J=400000n,N=Number(6n*K);
 const ceil=(n,d)=>(n+d-1n)/d,mx=(a,b)=>a>b?a:b,mn=(a,b)=>a<b?a:b;
 const EL=1781060000000000000n,EU=1781090000000000000n;
 const FL=Array(N+1).fill(0n),FU=FL.slice(),fL=FL.slice(),fU=FL.slice(),HL=FL.slice(),HU=FL.slice();
 let RL=S,RU=S;
 for(let n=1;n<=N;n++){
   const i=BigInt(n),k=Number(K);
   if(i<=3n*K){FL[n]=2n*EL*K/i;FU[n]=ceil(2n*EU*K,i)}
   else{FL[n]=((i-1n)*FL[n-1]+fL[n-1-k])/i;FU[n]=ceil((i-1n)*FU[n-1]+fU[n-k],i)}
   if(i>2n*K){fL[n]=((i-1n)*fL[n-1]+FL[n-k])/i;fU[n]=ceil((i-1n)*fU[n-1]+FU[n-1-k],i)}
   FL[n]=mx(FL[n],S);fU[n]=mn(fU[n],S);
   if(n>1){FU[n]=mn(FU[n],FU[n-1]);fL[n]=mx(fL[n],fL[n-1])}
   if(FL[n]>FU[n]||fL[n]>fU[n])throw Error("linear enclosure");
   if(i>2n*K){const den=(i-1n)**2n*i*i,num=K*K*(2n*i-1n);RL-=ceil(num*HU[n-2*k],den);RU-=num*HL[n-1-2*k]/den}
   HL[n]=RL*i*i/(K*K);HU[n]=ceil(RU*i*i,K*K);
   if(!(0n<HL[n]&&HL[n]<=HU[n]))throw Error("Dickman enclosure");
 }
 const D=100000n,B=99990n,eta=S/100000n;
 const rows=[
 ["previous",70620n,70600n,13600n,70390n,68050n],
 ["previous",70620n,70600n,13800n,70280n,68050n],
 ["previous",70830n,70810n,15000n,69780n,68290n],
 ["previous",71650n,71630n,17000n,69540n,69260n],
 ["new",70607n,70595n,13600n,70388n,68043n],
 ["new",70611n,70599n,13800n,70273n,68046n],
 ["new",70817n,70805n,15000n,69777n,68286n],
 ["new",71635n,71623n,17000n,69533n,69255n]];
 return rows.map(([label,theta,A,a,b,c])=>{
   if(!(A+10n<theta&&0n<a&&a<c&&c<A&&c<b&&b<B&&4n*b>200010n))throw Error("levels");
   let I1=0n,I2=0n;const first=a*J/D,split=c*J/D,last=b*J/D;
   if(first*D!==a*J||split*D!==c*J||last*D!==b*J)throw Error("mesh");
   for(let j=first;j<last;j++){
      const wn=last-j,wd=j*last,k=Number(((j<split?A:B)*J-(j+1n)*D)*K/(a*J));
      if(k<=0||k>N)throw Error("grid");
      if(j<split)I1+=ceil(wn*FU[k],wd);
      else I2+=ceil(wn*8n*EU*D*S,wd*a*HL[k]);
   }
   const f=fL[Number(A*K/a)],W=(f-eta)*(4n*b-200010n)/b-I1-I2-eta;
   return {label,EH:String(theta),A:String(A),a:String(a),b:String(b),c:String(c),denominator:String(D),eta_scaled:String(eta),scale:String(S),K:String(K),J:String(J),f_lower_scaled:String(f),I1_upper_scaled:String(I1),I2_upper_scaled:String(I2),weighted_margin_lower_scaled:String(W),pass:W>0n};
 });
}
console.log(JSON.stringify(verify(), null, 2));
