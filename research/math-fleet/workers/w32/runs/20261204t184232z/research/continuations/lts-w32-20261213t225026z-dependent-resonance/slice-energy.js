function sliceDP(q,L){
 const shifts=[];for(let a=0;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++)if(0<=c-a+b&&c-a+b<q)shifts.push([a,b,c]);
 let A=[1n],S=[1n],s=1,output=[];
 for(let ell=1;ell<=L;ell++){
  const m=s+q-1,B=new Array(m*m*m).fill(0n),T=new Array(m).fill(0n);
  for(let x=0;x<s;x++)for(let y=0;y<s;y++)for(let z=0;z<s;z++){
   const v=A[(x*s+y)*s+z];if(v===0n)continue;
   for(const [a,b,c] of shifts){const k=((x+a)*m+y+b)*m+z+c;B[k]+=v}
  }
  for(let k=0;k<s;k++)for(let a=0;a<q;a++)T[k+a]+=S[k];
  A=B;S=T;s=m;const h=Math.floor(ell*(q-1)/2),U=S[h]**2n,E=A[(h*s+h)*s+h]**2n,base=BigInt(q)**BigInt(2*ell);
  output.push({q,ell,S:String(S[h]),e:String(A[(h*s+h)*s+h]),U:String(U),E:String(E),ambient:String(base),growth_numerator:String(U**3n),growth_denominator:String(2n**BigInt(ell)*E),growth_positive:U**3n>2n**BigInt(ell)*E});
 }return output;
}
console.log(JSON.stringify([...sliceDP(4,14),...sliceDP(5,11)]));
