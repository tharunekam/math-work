function verifyModulusSupply(){
 const B=[10n,3n,3n,1n],T=[1n,1n,0n,1n],I=[1n,0n,0n,1n];
 function mul([a,b,c,d],[e,f,g,h]){return [a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]}
 function pow(A,e){let V=I;for(;e>0;e=Math.floor(e/2)){if(e%2)V=mul(V,A);A=mul(A,A);}return V;}
 const rows=[];
 for(const [J,h] of [[14,1],[18,2],[21,3],[32,3]]){
  const N=pow(B,J+5*(h+1))[0]**2n, levels=new Set(), vectors=new Set(), groups=new Map(), lim=mul(T,B);let tested=0;
  function visit(i,left,W){if(left>J-i)return;if(i<J){visit(i+1,left,mul(W,B));if(left)visit(i+1,left-1,mul(W,lim));return;}
   tested++;const x=W[0],y=W[2];const key=[x,y].join(',');if(vectors.has(key))throw Error('column duplicate');vectors.add(key);
   let P=B,t=1;for(;;){const Q=mul(P,B);if(16n*Q[2]*y>N)break;P=Q;t++;}
   const step=P[2]*y,base=P[2]*x+P[3]*y,a=(N-base+step-1n)/step;if(a<9n||a>176n)throw Error('adjustment');
   const U=mul(pow(T,Number(a)),W),A=mul(P,U),n=A[2],k=U[0]**2n-3n*U[0]*U[2]-U[2]**2n;
   if(n<N||16n*n>=17n*N||k<=0n||2n*k>=n||A[0]*A[3]-A[1]*A[2]!==1n||(A[0]**2n-k)%n!==0n)throw Error('modular witness');
   if(50n*y*y>=k||k>=40000n*y*y||y>=P[2])throw Error('dyadic scale');levels.add(String(n));
   const id=t+','+String(a);if(!groups.has(id))groups.set(id,new Set());const G=groups.get(id);if(G.has(String(n)))throw Error('same prefix duplicate');G.add(String(n));
  }
  visit(0,h,I);rows.push({J,h,enumerated:tested,differentLevels:levels.size,prefixGroups:groups.size,largestCommonPrefixGroup:Math.max(...Array.from(groups.values(),s=>s.size)),dyadicStart:String(N)});
 }
 return rows;
}
console.log(JSON.stringify(verifyModulusSupply(),null,2));
