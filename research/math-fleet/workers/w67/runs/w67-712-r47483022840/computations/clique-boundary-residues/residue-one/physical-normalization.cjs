function verify(){
 function choose(n,k){if(k>n)return 0n;let c=1n;for(let i=0;i<k;i++)c=c*BigInt(n-i)/BigInt(i+1);return c}
 let ranks=0,orders=0,counts=0
 for(let r=7;r<=151;r+=6){ranks++;for(let n=r+3;n<=r+30;n++){orders++
   const R=BigInt(r),D=BigInt(n-r+1),t=D-1n,Z=(R+2n)*(R+3n),g=R*((R+1n)*(R+3n)-2n)
   const A=choose(n,r-1),C=choose(n,r),V=choose(n,r+1)
   if(A*D!==R*C||V*(R+1n)!==C*t)throw Error('binomial cancellation')
   for(const E of [0n,1n,C/2n,3n*C/4n,(R-1n)*C/R,C-1n,C]){
     const lhs=A*(V*R*(R+5n)+2n*Z*E*t),rhs=Z*(R*E*(A*D-R*E)+A*V*R)
     const leading=(R+1n)*Z*(R*E*E-(R-2n)*E*C)-g*C*C
     const error=2n*Z*(R+1n)*E*C-g*C*C
     if((rhs-lhs)*(R+1n)*C!==A*(error-D*leading))throw Error('normalized margin')
     counts++
   }
 }}
 return {ranks,orders,counts,identity:'exact integer normalization',first_rank:7,last_rank:151}
}
console.log(JSON.stringify(verify(),null,2));
