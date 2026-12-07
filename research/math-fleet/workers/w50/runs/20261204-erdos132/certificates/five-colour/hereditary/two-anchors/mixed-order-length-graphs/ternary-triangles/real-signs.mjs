export function realSigns(m){
 const Q=10n**24n, ceil=(n,d)=>(n+d-1n)/d;
 function atan(inv){let lo=0n,hi=0n;for(let t=0n;t<32n;t++){const d=(2n*t+1n)*inv**(2n*t+1n),l=Q/d,h=ceil(Q,d);
   if(t%2n===0n){lo+=l;hi+=h;}else{lo-=h;hi-=l;}}
   return [lo,hi+ceil(Q,65n*inv**65n)];}
 const a=atan(5n),b=atan(239n),lo=16n*a[0]-4n*b[1],hi=16n*a[1]-4n*b[0];
 if(!(3n*Q<lo&&hi<4n*Q))throw Error('Machin bounds');
 const cos=Array.from({length:m},(_,j)=>{
   const h=BigInt(Math.min(j,m-j)),M=BigInt(m),ang=2n*lo*h/M;
   const err=ceil(2n*(hi-lo)*h,M)+1n;
   let l=Q,r=Q,f=1n;
   for(let k=1n;k<=40n;k++){f*=k;if(k%2n)continue;const den=f*Q**(k-1n),num=ang**k,lower=num/den,upper=ceil(num,den);
    if(k%4n===0n){l+=lower;r+=upper;}else{l-=upper;r-=lower;}}
   const rem=ceil(4n**41n*Q,f*41n);return [l-err-rem,r+err+rem];});
 function longer(v){let l=-Q;
   for(const a of v)for(const b of v){let ta=a>=0?a:-a-1,tb=b>=0?b:-b-1;const [x,y]=cos[(ta-tb+m)%m];l+=(a<0)===(b<0)?x:-y;}
   return l>0n;}
 return {longer,pi:[String(lo),String(hi),String(Q)]};
}