function fullTiny(m,a,c,r){
 const q=2**m,n=2*m,N=q*q,mask=N-1;let low=1,log,exp;
 for(;low<N;low+=2){log=new Uint16Array(N);exp=new Uint16Array(mask);let x=1,k=0;do{log[x]=k;exp[k++]=x;x*=2;if(x>=N)x^=N+low}while(x!==1&&k<=mask);if(k===mask)break}
 const base=2**a+2**c,d=base+(q-1)*((((r-base)*(q/2)%(q+1))+q+1)%(q+1));let count=new Uint16Array(N),out=0,hi=0;const pw=x=>x?exp[log[x]*d%mask]:0;
 for(let x=0;x<N;x+=2){let y=pw(x)^pw(x+1);count[y]+=2;if(count[y]>hi){out=y;hi=count[y]}}
 let xs=[];for(let x=0;x<N;x++)if((pw(x)^pw(x^1))===out)xs.push('0x'+x.toString(16));return {m,a,c,r,n,modulus_hex:'0x'+(N+low).toString(16),exponent:String(d),maximum:hi,output_hex:'0x'+out.toString(16),inputs_hex:xs}}

console.log(JSON.stringify([fullTiny(6,3,5,7),fullTiny(6,2,4,29)],null,2));
