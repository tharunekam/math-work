"use strict";
function improve(source,p=4,m0=128){
 if(!Number.isSafeInteger(p)||p<1||p>64||!Number.isSafeInteger(m0)||m0<2||m0>4096)throw Error('KL integer parameters');
 const marker='loss=add(loss,[J.reduce((s,j)=>s+e[j]**2n,0n),Z*L]);';
 const code=`const oldLoss=[J.reduce((s,j)=>s+e[j]**2n,0n),Z*L],Q=10n**20n,p=${p}n;
  const floors=F.map((v,i)=>v[g]*J.reduce((a,j)=>a<M[i][j]?a:M[i][j],M[i][J[0]]));let rounded=0n;
  function up(a,b){if(a<0n||b<=0n)throw Error('invalid positive KL fraction');return (a+b-1n)/b;}
  for(let i=0;i<n;i++)if(floors[i])for(const j of J){
   const mass=M[i][j]*F[i][g],B=L*mass,c=floors[i]*e[j];
   if(!mass||!c)continue;if(c< -B)throw Error('nonpositive repair denominator');
   const ZL=Z*L,N=Q*c*c;let sum=0n;
   if(c>0n){
    sum=up(N,2n*p*ZL*B);
    for(let a=1n;a<p;a++)sum+=up(N*(p-a),p*ZL*(p*B+a*c));
   }else{
    for(let a=1n;a<2n*p;a+=2n)sum+=up(N*(2n*p-a),p*ZL*(2n*p*B+a*c));
   }
   let fast=B;if(c>=0n)fast=2n*B;else if(2n*(B+c)>fast)fast=2n*(B+c);
   const fastCap=up(N,ZL*fast);rounded+=sum<fastCap?sum:fastCap;
  }const newLoss=rounded*oldLoss[1]<=Q*oldLoss[0]?[rounded,Q]:oldLoss;loss=add(loss,newLoss);`;
 if(source.split(marker).length!==2)throw Error('old KL source');
 let s=source.replace(marker,code);
 const b='if(loss[0]>=loss[1]||contributions.some(x=>x[0]<0n))return {status:"outside comparison"};';
 const t=`if(contributions.some(x=>x[0]<0n))return {status:"outside comparison"};
  const Qexp=10n**18n,D=(loss[0]*Qexp+loss[1]-1n)/loss[1];let m=${m0}n;while(m*Qexp<=2n*D)m*=2n;
  const num=(m*Qexp-D)**m,den=(m*Qexp)**m;
  let factor=[num,den];
  if((loss[1]-loss[0])*den>num*loss[1])factor=[loss[1]-loss[0],loss[1]];
  if(D<=Qexp){const p=6n*Qexp**3n-6n*D*Qexp**2n+3n*D**2n*Qexp-D**3n,q=6n*Qexp**3n;
   if(p*factor[1]>q*factor[0])factor=[p,q];}`;
 if(s.split(b).length!==2)throw Error('tangent factor hook');
 s=s.replace(b,t).replace('const numerator=Z*(loss[1]-loss[0])*k.reduce','const numerator=Z*factor[0]*k.reduce').replace('BigInt(m)**BigInt(m),1n)*loss[1];\n  return {status:"bound"','BigInt(m)**BigInt(m),1n)*factor[1];\n  return {status:"bound"');
 if(!s.includes('BigInt(m)**BigInt(m),1n)*factor[1]'))throw Error('exp denominator hook');return s;
}
module.exports={improve};