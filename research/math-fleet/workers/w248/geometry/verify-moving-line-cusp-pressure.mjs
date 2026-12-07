function movingRows(){
 const Q=100000000n,K=10000n,Bsum=268458800n+240117620n,eta=172918n+153480n,P=100000n;
 return [[670000,3800,3050],[680000,2250,1800],[681658,1990,1600],[685000,1470,1180],[690000,695,560],[692000,385,310],[693000,230,185],[694000,75,60],[694400,13,10]].map(([c,s,t])=>{
 const den=4n*K*P*Q;
 const E=BigInt(c)*Bsum*2n*K-(30n*K+eta)*P*Q;
 const total=v=>E+2n*eta*BigInt(v)*Q;
 if(total(s)>=2n*den || total(t)+4n*BigInt(t)*den/P>=2n*den)throw Error('moving exponent '+c);
 // a power saving small enough for Markov, for both total and all-fiber bounds.
 let slack=2n*den-total(s);const slack2=2n*den-total(t)-4n*BigInt(t)*den/P;if(slack2<slack)slack=slack2;
 const delta=slack*1000000n/(4n*den);if(delta<1n)throw Error('no displayed saving');
 return {radiusPer100000:c,meanHeightExponentPer100000:s,rankExponentPer100000:100000+4*s,simultaneousHeightExponentPer100000:t,savingPerMillion:Number(delta)};
 });
}
console.log(JSON.stringify(movingRows(),null,2));
