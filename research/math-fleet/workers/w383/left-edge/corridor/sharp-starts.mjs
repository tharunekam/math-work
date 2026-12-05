function scan(W,T,P,Kwhite,Kblack){
 const M=(1n<<BigInt(W))-1n,next=x=>((x<<2n)^((x<<1n)|x))&M, start=87835;
 let x=1n,ring=Array(P),lastMismatch=-1,lastMismatchHalf=-1,marksW=0,marksB=0,badW=-1,badB=-1,minW=T,minB=T,rep=0;
 for(let t=0;t<=T+2*P;t++){
  if(t>=P&&ring[t%P]!==x)lastMismatch=t-P;
  if(t>=P/2&&ring[(t+P/2)%P]!==x)lastMismatchHalf=t-P/2;
  if(t>=start&&t<T+P){
   let max=Math.min(W-3,t-2),wo=0,bo=0,MK=(~x)&(x>>2n);
   if(max>=Kwhite){let b=(MK>>BigInt(Kwhite))&((1n<<BigInt(max-Kwhite+1))-1n);wo=Boolean(b&(b-1n));}
   if(max>=Kblack){let b=(MK>>BigInt(Kblack))&((1n<<BigInt(max-Kblack+1))-1n);bo=Boolean(b);}
   if(!wo){badW=t;marksW++};if(!bo){badB=t;marksB++}
  }
  ring[t%P]=x;x=next(x);
 }
 return {W,T,P,Kwhite,Kblack,range:[start,T+P-1],lastMismatch,lastMismatchHalf,failedWhite:marksW,failedBlack:marksB,lastWhite:badW,lastBlack:badB};
}
function finiteExceptions(){
 const W=87932,T=87892,M=(1n<<BigInt(W))-1n;let x=1n,s='';
 const start=87823;
 for(let i=0;i<=T;i++){if(i>=start)s+=((x>>BigInt(i))&1n).toString();x=((x<<2n)^((x<<1n)|x))&M;}
 const report=(bit,k,covered)=>{let failures=[],cases=[];for(let i=start;i<covered;i++){
  let n=0;while(i+n<=T&&s[i+n-start]===bit)n++;if(i+n>T)throw Error('unclosed');if(n>Math.max(0,i-k))failures.push([i,n]);cases.push([i,n]);}
 return {k,covered,violations:failures,threshold:failures.at(-1)[0]+1,adjacent:cases.slice(-10)};};
 return {width:W,time:[start,T],center:s,white:report('0',87835,87843),black:report('1',87845,87851)};
}
const first=scan(87868,117324,32,87835,87845),second=scan(87932,117324,32,87835,87845),short=finiteExceptions();
if(first.lastMismatch!==117323||second.lastWhite!==87842||second.lastBlack!==87850||short.white.threshold!==87838||short.black.threshold!==87848)throw Error('replay mismatch');
console.log(JSON.stringify({stablePrefix:first,transientPrefix:second,earlyCenter:short},null,2));
