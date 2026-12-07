function divisionMod(p,r,x,N=210768){const m=y=>(y%p+p)%p,A=m(6*r*r-2),xx=m(x*x);return m(xx*xx+12*A*xx+(-8*m(A*A*A)-108*m(m(N)*m(N))+16)*x-12*A*A);}
const received={};
for(let r=0;r<=400;r++){
 const p=[5,11,13,17,19,23,41].find(p=>Array.from({length:p},(_,x)=>x).every(x=>divisionMod(p,r,x)!==0));
 if (!p) throw Error("missing branch "+r);
 received[p]=(received[p]||0)+1;
}
const N=210768;
if(6*401**2-2<4*N+4) throw Error("bound");
console.log(JSON.stringify({N,range:[0,400],count:401,maximumPrime:41,counts:received}));
