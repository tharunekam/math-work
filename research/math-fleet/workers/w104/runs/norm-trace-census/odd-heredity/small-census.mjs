function smallOrder(g,h){const m=g*h,n=2*m,q=2**m,N=2**n,M=N-1;let low,log,exp;for(low=1;low<N;low+=2){exp=new Uint32Array(M);log=new Uint32Array(N);let v=1,k=0;do{exp[k]=v;log[v]=k++;v*=2;if(v>=N)v^=N+low}while(v!==1&&k<=M);if(k===M)break}
 const rows=[];for(let j=1;j<h;j++){const base=q-1-2**(g*j),d=base+(q-1)*((((1-base)*(q/2))%(q+1)+q+1)%(q+1));let bins=new Uint16Array(N),best=0,tar=0;const pw=x=>x?exp[(log[x]*d)%M]:0;for(let x=0;x<N;x+=2){let y=pw(x)^pw(x+1);bins[y]+=2;if(bins[y]>best){best=bins[y];tar=y}}let xs=[];for(let x=0;x<N;x++)if((pw(x)^pw(x^1))===tar)xs.push(x);rows.push({j,exponent:String(d),maximum:best,output:tar,inputs:xs})}return {g,h,n,modulus:N+low,rows}}

console.log(JSON.stringify([[1,5],[1,7],[2,5]].map(([g,h])=>smallOrder(g,h)),null,2));
