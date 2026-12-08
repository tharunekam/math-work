// Standalone Node.js exact integer checker; analytic hypotheses are not checked.
function verify(){
 const K=40000n,J=100000n,S=10n**22n,ceil=(n,d)=>(n+d-1n)/d, min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
 function logunit(n,d){
  const u=n-d,v=n+d;let l=0n,h=0n;
  for(let k=0n;k<45n;k++){let t=2n*k+1n, num=2n*S*u**t,den=t*v**t;l+=num/den;h+=ceil(num,den)}
  h+=ceil(2n*S*u**91n,91n*v**89n*(v*v-u*u));return [l,h]
 }
 const n=100000n;let hlo=0n,hhi=0n;for(let k=1n;k<=n;k++){hlo+=S/k;hhi+=ceil(S,k)}
 let k=0n,d=1n;while(n>2n*d){k++;d*=2n}
 const [ll,lu]=logunit(n,d),[l2,u2]=logunit(2n,1n);
 const gl=hlo-lu-k*u2-ceil(S,n),gu=hhi-ll-k*l2;
 function exponential(x,upper){let s=S,fact=1n;for(let k=1n;k<40n;k++){fact*=k;let num=x**k,den=fact*S**(k-1n);s+=upper?ceil(num,den):num/den}
  if(upper){fact*=40n;s+=ceil(x**40n*41n,fact*S**38n*(41n*S-x)) / S +1n;}return s}
 // Tail x^40/40!/(1-x/41), in scaled units; use explicit ceiling.
 function expUpper(x){let s=S,f=1n;for(let k=1n;k<40n;k++){f*=k;s+=ceil(x**k,f*S**(k-1n))}f*=40n;return s+ceil(41n*x**40n,f*S**38n*(41n*S-x))}
 const eL=exponential(gl,false),eU=expUpper(gu);
 if(!(eL>0n&&eU>=eL))throw Error("gamma enclosure");
 const C1L=2n*eL,C1U=2n*eU,C2U=ceil(8n*eU*eU,S);
 const N=Number(9n*K),ki=Number(K),FL=Array(N+1).fill(0n),FU=FL.slice(),fL=FL.slice(),fU=FL.slice(),HL=FL.slice(),HU=FL.slice(),SU=FL.slice();
 let RL=S,RU=S;
 for(let i=1;i<=N;i++){
  const t=BigInt(i),p=t-1n;
  if(i<=3*ki){FL[i]=C1L*K/t;FU[i]=ceil(C1U*K,t)}
  else {FL[i]=(p*FL[i-1]+fL[i-1-ki])/t;FU[i]=ceil(p*FU[i-1]+fU[i-ki],t)}
  if(i>2*ki){fL[i]=(p*fL[i-1]+FL[i-ki])/t;fU[i]=ceil(p*fU[i-1]+FU[i-1-ki],t)}
  FL[i]=max(FL[i],S);fU[i]=min(fU[i],S);
  if(i>1){FU[i]=min(FU[i],FU[i-1]);fL[i]=max(fL[i],fL[i-1])}
  if(FL[i]>FU[i]||fL[i]>fU[i])throw Error("linear enclosure at "+i);
  if(i>2*ki){const den=p*p*t*t,num=K*K*(2n*t-1n);RL-=ceil(num*HU[i-2*ki],den);RU-=num*HL[i-1-2*ki]/den}
  HL[i]=RL*t*t/(K*K);HU[i]=ceil(RU*t*t,K*K);
  if(HL[i]<=0n||HU[i]<HL[i])throw Error("Selberg enclosure at "+i);
  SU[i]=ceil(C2U*S,HL[i]);if(i>1)SU[i]=min(SU[i],SU[i-1])
 }
 const rows=[];
 // level A is scaled by 10000; alpha,beta by 1000. Same finite partition rules.
 for(const [label,A,a,b,target] of [["BV-P4",4998n,104n,595n,4n],["conditional-P3-low-level",7080n,137n,705n,3n],["conditional-P3-same-roughness",7180n,170n,697n,3n]]){
  const B=9999n,eta=S/10000n;let I=0n,lin=0,sel=0,maxlin=0n;
  const norm=ceil(1000n*S*S,a*eL),start=a*J/1000n,stop=b*J/1000n;
  const index=(level,r)=>Number((level*J-10000n*r)*K/(10n*J*a));
  for(let j=start;j<stop;j++){
   const r=j+1n,k=index(B,r);if(!(k>0&&k<=N))throw Error("integer level");
   let v=ceil(SU[k]*norm,S),use=false;
   if(A*J-10000n*r>=100n*J){
    const k=index(A,r);if(!(k>0&&k<=N))throw Error("linear level");
    if(FU[k]<=v){v=FU[k];use=true;maxlin=r}
   }
   I+=ceil((b*J-1000n*j)*v,j*b*J);
   if(use)lin++;else sel++
  }
  const f=fL[Number(A*K/(10n*a))];if(f<=eta)throw Error("lower bound");
  const threshold=ceil(20001n*1000n*S,10000n*b)-S+ceil((I+eta)*S,f-eta);
  if(threshold>=target*S)throw Error("strict inequality "+label+" "+threshold);
  rows.push({label,A:String(A),a:String(a),b:String(b),target:String(target),linear_cells:lin,integer_cells:sel,max_linear_endpoint_numerator:String(maxlin),endpoint_denominator:String(J),f_lower:String(f),integral_upper:String(I),threshold_upper_scaled:String(threshold)})
 }
 return {scale:String(S),K:String(K),J:String(J),recurrence_rows:N,e_gamma_lower_scaled:String(eL),e_gamma_upper_scaled:String(eU),rows,exit:0}
}
console.log(JSON.stringify(verify(), null, 2));
