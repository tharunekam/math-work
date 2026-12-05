function primitive(m){
 const q=2**m,M=q-1,E=new Int32Array(M),L=new Int32Array(q);
 for(let k=3;k<q;k+=2){
   let x=1,j=0;do{E[j]=x;L[x]=j;let y=x*2;x=y>=q?y^(q+k):y;j++}while(j<M&&x!==1);
   if(j===M&&x===1)return {q,M,E,L,mod:q+k};
 }
 throw Error("no primitive modulus");
}
function gcd(a,b){while(b){let t=a%b;a=b;b=t}return a}
function runOverhang(){let rows=[];
 for(const m of [6,7]){const f=primitive(2*m),q=2**m,Q=q*q,M=Q-1;
 for(let h=q+1;h<=255;h+=2){let d=M+q-h,bins=new Uint32Array(Q);
  const F=x=>x?f.E[(f.L[x]*d)%M]:0;
  for(let x=0;x<Q;x+=2)bins[F(x)^F(x+1)]+=2;
  let hi=0,out=0,distribution={};
  for(let b=0;b<Q;b++){let n=bins[b];distribution[n]=(distribution[n]||0)+1;if(n>hi){hi=n;out=b}}
  let reps=[];for(let x=0;x<Q&&reps.length<3;x+=2)if((F(x)^F(x+1))===out)reps.push(x);
  rows.push({m,h,signed:q-h,d,low:f.mod-Q,unit:gcd(d,M)===1,uniformity:hi,output:out,pairs:reps,distribution});
 }}
 return rows;
}
console.log(JSON.stringify(runOverhang()));
