'use strict';
function sigma(n){let s=0n,w=1n;while(n){if(n&1n)s+=w;n>>=1n;w<<=2n;}return s;}
function F(x){return -3n*x*x-6n*sigma(x)+sigma(3n*x);}
function pop(v){let k=0;while(v){v&=v-1;k++;}return k;}
function offset(v){let x=0,i=0;while(v){if(v&1)x+=i;v>>>=1;i++;}return x;}
function main(){
 let cases=0,dense=0,gaps=0,nonadj=0,upperPairs=0,prefixTests=0,markBoundChecks=0;
 for(let R=3;R<=15;R++){
  const M=2**R,P=new Uint8Array(M),D=new Uint16Array(M),fv=Array(M);
  for(let i=0;i<M;i++){P[i]=pop(i);D[i]=offset(i);if(i&1)fv[i]=F(BigInt(i));}
  const A=(v,b)=>P[v]*b+D[v];
  for(let x=1;x<M;x+=2){const y=3*x%M,g=Math.floor(3*x/M),z=Number((fv[x]+BigInt(g))&BigInt(M-1));
   for(let h=2;h<=R;h++){
    const H=2**h,L=R-h,N=2**L,p=x%H,q=Math.floor(3*p/H),aa=N-1-Math.floor(x/H),bb=N-1-Math.floor(y/H),c=2-q,K=R+h,
      U=L*K+L*(L-1)/2,C=c?K+(c===2?1:0):0;
    if(bb!==(3*aa+c)%N)throw Error('hole word');
    const da=A(bb,K)-A(aa,K);
    if(2*da>U+P[aa]+C)throw Error('area');
    if(z%H!==Number((fv[p]+BigInt(g))&BigInt(H-1)))throw Error('local residue');cases++;upperPairs++;
    const d0=A(p,R)-A(y%H,R),az=Math.min(...[0,1,2].map(t=>A(Number((fv[p]+BigInt(t))&BigInt(H-1)),2*R)));
    const actual=A(y,R)+A(z,2*R)-A(x,R);
    if(2*actual<2*az-2*d0-U-L-C)throw Error('prefix underestimate');prefixTests++;
    if(p===H-1){let required=0;for(let i=4;i<h;i+=2)required+=2**i;if((z&required)!==required)throw Error('alternating');dense++;}
    if(p===1){const required=H-4;if((z&required)!==required)throw Error('gap');gaps++;}
    if((p&(p>>1))===0){if(fv[p]!==-3n*BigInt(p)**2n-sigma(BigInt(p)))throw Error('nonadj');nonadj++;}
   }
  }
 }
 for(let R=8192;R<=100000;R++){for(const [case_,h] of [[0,Math.ceil(9*R/20)],[1,Math.ceil(3*R/10)]]){
  const L=R-h,U=(R+h)*L+L*(L-1)/2,fac=R*R/64;
  let z=0;if(case_===0){const m=Math.max(0,Math.ceil((h-4)/2));z=m*(2*R+4)+m*(m-1);}
  else{z=(h-2)*(2*R+2)+(h-2)*(h-3)/2;}
  const bound=case_===0?z-R-1-(U+L)/2:z+(R+1)-(U+L+R+h+1)/2;
  if(bound<=fac)throw Error('rounded arithmetic');markBoundChecks++;
 }}
 return {wordAndHoleCases:cases,upperPairBounds:upperPairs,wholeCompletionBoundChecks:prefixTests,solidPrefixChecks:dense,initialGapChecks:gaps,nonadjacentSeedChecks:nonadj,roundedInequalities:markBoundChecks};
}
console.log(JSON.stringify(main(),null,2));