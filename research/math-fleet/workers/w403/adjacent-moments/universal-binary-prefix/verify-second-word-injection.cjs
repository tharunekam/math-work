'use strict';
function spread(n){let s=0n,b=1n;while(n){if(n&1n)s+=b;n>>=1n;b<<=2n;}return s;}
function f(x){return -3n*x*x-6n*spread(x)+spread(3n*x);}
function image(R,x,b=0n){const M=1n<<BigInt(R);return (3n*x/M+f(x)+3n*b)&(M-1n);}
function inverse(R,z,b=0n){
 if(R<3)throw Error('inverse requires R>=3');const M=1n<<BigInt(R),w=(z-3n*b)&(M-1n),r=w&7n;
 let a,k;if(r<=2n){a=3n;k=r;}else if(r>=4n&&r<=6n){a=1n;k=r-4n;}else{return null;}
 for(let j=2;j<=R-2;j++){const cut=(1n<<BigInt(j+2))-1n;if((f(a)&cut)!==((w-k)&cut))a+=1n<<BigInt(j);}
 const v=[a,a+M/2n].filter(x=>3n*x/M===k && image(R,x,b)===z);if(v.length>1)throw Error('ambiguous');return v[0]??null;
}
function rawWords(R,x,b,remote){
 const M=1n<<BigInt(R),mask=M**3n-1n;const tw=(x<<BigInt(R))+(b<<BigInt(2*R))+remote;
 let sum=0n,pair=0n;for(let i=0,a=tw;a;i++,a>>=1n)if(a&1n){const w=1n<<BigInt(i);pair+=w*sum;sum+=w;}
 const rhs=(1n+3n*sum+12n*pair)&mask;let s=0n,e2=0n,word=0n;
 for(let i=R;i<3*R;i++){const y=rhs-1n-s-2n*e2;if((y>>BigInt(i))&1n){const w=1n<<BigInt(i);e2+=s*w;s+=w;word+=w;}}
 if(((1n+s+2n*e2)&mask)!==rhs)throw Error('raw decoder');return [(word>>BigInt(R))&(M-1n),(word>>BigInt(2*R))&(M-1n)];
}
function main(){
 let verified=0,decode=0,nonimages=0,pairs=0,raw=0;
 for(let R=3;R<=14;R++){const M=1n<<BigInt(R);
  for(const b of [0n,M-1n,(0x5a5a5an&(M-1n))]){const seen=new Set();
   for(let x=1n;x<M;x+=2n){let z=image(R,x,b);if(seen.has(Number(z)))throw Error('not injective');seen.add(Number(z));verified++;
    if(R<=10){const [a,s]=rawWords(R,x,b,(M**3n)*(M+3n));if(a!==(3n*x&(M-1n))||s!==z)throw Error('raw mismatch');raw++;}
   }
   for(let z=0n;z<M;z++){let x=inverse(R,z,b);if((x===null)===seen.has(Number(z)))throw Error('inverse false image');if(x!==null&&image(R,x,b)!==z)throw Error('inverse failed');if(x===null)nonimages++;decode++;}
  }
 }
 function val(n){n=n<0n?-n:n;if(!n)throw Error('zero');let v=0;while(!(n&1n)){v++;n>>=1n;}return v;}
 for(let a=1n;a<512n;a+=2n)for(let b=a+4n;b<512n;b+=4n){if(val(f(a)-f(b))!==val(a-b)+1)throw Error('valuation');pairs++;}
 return {oddForwardCases:verified,allOutputInverseCases:decode,correctRejectedNonimages:nonimages,literalMomentComparisons:raw,withinClassValuationPairs:pairs,
 theorem:"one or zero odd exceptional inputs per second ordinary word, for each fixed high tail and R>=3"};
}

function general(){
 let classPairs=0,orderWidths=0,oddInputs=0,injectivePowers=0,seenMax=0;
 function ord(n){n=n<0n?-n:n;let j=0;while(n&&!(n&1n)){j++;n>>=1n;}return j;}
 const P=x=>(x*x+3n*spread(x))/4n;
 for(let x=1n;x<257n;x+=2n)for(let y=x+2n;y<257n;y+=2n){if(ord(P(y)-P(x))!==ord(y-x)-1)throw Error('odd-class isometry');classPairs++;}
 for(let d=3n;d<=33n;d+=2n){const h=ord(d-1n),q=1n<<BigInt(h),k=(d-1n)/q,lim=Number((k+1n)/2n);
  for(let R=2*h+1;R<=Math.min(14,2*h+7);R++){const M=1n<<BigInt(R),m=M-1n,occ=new Uint16Array(Number(M));
   for(let x=1n;x<M;x+=2n){const G=-d*(d-1n)/2n*x*x-d*(d+1n)/2n*spread(x)+spread(d*x);
    if((G+2n*k*q*P(x))%(2n*q*q)!==0n)throw Error('class encoding');
    const z=Number((d*x/M+G)&m);if(++occ[z]>lim)throw Error('sharp fiber bound');seenMax=Math.max(seenMax,occ[z]);oddInputs++;}
   orderWidths++;if(k===1n)injectivePowers++;
  }
 }
 return {isometryPairs:classPairs,oddOrderWidthPairs:orderWidths,normalizedInputs:oddInputs,powerPlusOneWidthChecks:injectivePowers,largestObservedFiber:seenMax};
}

console.log(JSON.stringify({...main(),general:general()},null,2));