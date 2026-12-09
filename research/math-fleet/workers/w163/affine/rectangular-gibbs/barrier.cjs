function barrier(){
 const rank=(rows,n)=>{let a=rows.slice(),k=0;for(let j=0;j<n;j++){let i=a.findIndex((v,i)=>i>=k&&((v>>j)&1));if(i<0)continue;[a[k],a[i]]=[a[i],a[k]];for(let t=k+1;t<a.length;t++)if((a[t]>>j)&1)a[t]^=a[k];k++}return k};
 const tr=(a,n)=>Array.from({length:n},(_,j)=>a.reduce((v,r,i)=>v|(((r>>j)&1)<<i),0));
 let cases=0;
 for(let q=2;q<=14;q+=2){
 const J=Array.from({length:q},(_,i)=>1<<(i^1)),E=Array.from({length:q},(_,i)=>i%2?3<<(i-1):2<<i),ET=tr(E,q),I=Array.from({length:q},(_,i)=>1<<i);
 const A=J.map((v,i)=>v|(E[i]<<q)).concat(ET.map((v,i)=>v|(J[i]<<q))),M=I.map(v=>v<<q).concat(I),B=A.map((v,i)=>v^M[i]);
 if(rank(A,2*q)!==q||rank(B,2*q)!==q||rank(J,q)!==q||rank(E,q)!==q||rank(E.map((v,i)=>v^I[i]),q)!==q||rank(M,2*q)!==2*q)throw Error("full rank barrier");cases++;
 }
 return {cases}
}
console.log(JSON.stringify(barrier()));
