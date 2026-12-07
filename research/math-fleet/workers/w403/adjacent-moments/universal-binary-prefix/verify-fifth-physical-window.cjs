'use strict';
const bit=(x,i)=>Number(x>>BigInt(i)&1n), pop=x=>{let s=0;while(x){x&=x-1n;s++;}return s;}, pow=(k)=>1n<<BigInt(k), mask=(n)=>pow(n)-1n, norm=(x,l)=>BigInt.asUintN(l,x),spread=(x,k)=>{let w=0n;for(let i=0;x;i++,x>>=1n)if(x&1n)w+=pow(k*i);return w;};
function events(x){const out=[];for(let i=0;i<=x.toString(2).length;i++){let d=bit(x,i)-(i?bit(x,i-1):0);if(d)out.push([i,-d]);}return out;}
function moment(d,ms,N){let e=[1n];for(let i of ms){e.push(0n);for(let j=e.length-1;j>0;j--)e[j]=norm(e[j]+(e[j-1]<<BigInt(i)),N);}let w=1n,c=1n;for(let i=1;i<e.length;i++){c=norm(c*BigInt(d+i-1),N);w=norm(w+c*e[i],N);}return w;}


function fullWindowPhase(){let tests=0,atoms=0,checked=0,special=0;let seed=3076;const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};let table=[];
 for(let r=0;r<12;r++){let M=pow(r),v=4230n*M*M-79892n*M**3n,w=(-13n*v%4095n+4095n)%4095n,ones=pop(w);if(ones!==(r%3===1?7:5))throw Error('height residue');table.push({Rmod12:r,word:Number(w),ones});}
 function pieces(v,k){return events(v).map(([i,s])=>[k*i,BigInt(s)]);}
 for(let R=24;R<=89;R++)for(let rep=0;rep<3;rep++){let M=pow(R),t=norm(BigInt(rng())+(BigInt(rng())<<32n)+(BigInt(rng())<<64n),R);if(rep===1)t=norm((pow(1+rng()%R)-1n)<<BigInt(rng()%R),R);
 let X=M-1n+M*t+M**2n*norm(BigInt(rng()),R),Y=3n*X,lo=norm(Y,R),z=norm(Y/M-3n*X*X-6n*spread(X,2)+spread(Y,2),R);
 let D=15n;function inv(a,k){let t=1n;for(let i=1;i<k;i*=2)t=norm(t*(2n-a*t),Math.min(2*i,k));return t;}
 if(z!==norm(3n*t-10n*inv(3n,R),R))throw Error('actual low second word');
 let ref=norm(-10n*inv(3n,R),R),corr=0n;for(let i=0;2*i<R;i++)corr+=BigInt(bit(z,i)-bit(ref,i))*pow(2*i);
 if(norm(D*(spread(z,2)-corr)+196n,R)!==0n)throw Error('spread -10/3');
 let cells=new Map(),top=4*R;function add(a,k){if(a>=top)return;cells.set(a,(cells.get(a)||0n)+k*pow(a));atoms++;}
 function one(v,k,b,coef){for(let[j,s]of pieces(v,k))add(b+j,coef*s);}function two(v,k,w,l,b,coef){for(let[j,s]of pieces(v,k))for(let[i,t]of pieces(w,l))add(b+j+i,coef*s*t);}
 one(lo,2,R,105n);one(X,3,2*R,900n);one(Y,3,2*R,-90n);
 two(X,2,Y,2,3*R,-210n);two(Y,2,Y,2,3*R,-35n);two(X,1,Y,3,3*R,-540n);one(Y,4,3*R,126n);add(3*R,-4116n);
 let cumulative=0n;for(let i=0;i<4*R;i++){cumulative+=cells.get(i)||0n;if(i<3*R+16)continue;
 if((cumulative-4230n*M*M+79892n*M**3n)%315n!==0n)throw Error('partial absolute phase');checked++;}
 tests++;if(R%3===1)special++;}
 return {inputs:tests,sevenBitDensityInputs:special,nonintegralAtoms:atoms,alignedPartialResidues:checked,phaseTable:table};
}
function run(){let seed=0x7691426d;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};let tests=0,decoded=0,phaseTests=0,populated9=0,initialRun=0,integerOnly=0,affineInputs=0;
 for(let R=1;R<=54;R++)for(let k=0;k<18;k++){let N=5*R,M=pow(R),X=0n;for(let g=0;g<7;g++)X=(X<<32n)+BigInt(rnd());X=norm(X,4*R)|1n;if(k%3===0)X|=M-1n;if(k%5===0)X=norm(X,2*R);if(k===17)X=1n;
 let T=[];for(let i=0;i<4*R;i++)if(bit(X,i))T.push(i+R);if(k%7===0)T.push(6*R+9);const target=moment(3,T,N),e=[1n],fac=[1n];let mask=0n,W=1n;
 for(let i=R;i<N;i++)if(bit(target-W,i)){mask+=pow(i);decoded++;e.push(0n);fac.push(norm(fac[fac.length-1]*BigInt(fac.length),N));for(let j=e.length-1;j;j--)e[j]=norm(e[j]+(e[j-1]<<BigInt(i)),N);W=0n;for(let j=0;j<e.length;j++)W=norm(W+fac[j]*e[j],N);}
 let S=mask>>BigInt(R),Y=3n*X,sX=spread(X,2),sY=spread(Y,2),kX=spread(X,3),kY=spread(Y,3),lX=spread(X,4),lY=spread(Y,4);
 let B=-3n*X**2n-6n*sX+sY,C=X**3n+6n*X*sX+3n*X*sY+20n*kX-2n*kY,z=norm(Y/M+B,R),delta=spread(z,2)-spread(Y/M,2);
 let E=9n*sX**2n-90n*lX+6n*X**2n*sY-6n*sX*sY-sY**2n-12n*X*kY+6n*lY+delta;
 if(W!==target||S!==norm(Y+M*B+M**2n*C+M**3n*E,4*R)||z!==norm(S/M,R))throw Error('literal fourth coefficient');
 // The exact mod-3 numerator from 315 times the partial phase; retain all terms
 // with denominator 9. Every other term has denominator dividing 105.
 const endpoints=events(Y),arr=Array(R).fill(0),exact=Array(R).fill(0n);
 for(let[a,f]of endpoints)for(let[b,g]of endpoints){let k=2*(a+b);if(k<R){arr[k]+=f*g;exact[k]+=-35n*BigInt(f*g)*pow(k);}}
 let running=0,rat=0n,L=0;while(L<R&&bit(X,L))L++;
 for(let j=0;j<R;j++){running+=arr[j];rat+=exact[j];if((BigInt(running)-rat)%3n!==0n)throw Error('run signature');phaseTests++;
 if(running%3)populated9++;if(j<2*L&&L>=2){if(Boolean(running%3)===(j===6||j===7))throw Error('long prefix signature');initialRun++;}}
 tests++;}
 let fractions=0,min=12,periodMask=4095n;
 for(let n=1n;n<315n;n++)if(n%3n){const v=periodMask/315n*n,ones=pop(v);if(ones<2)throw Error('nine-phase spectral population');min=Math.min(min,ones);fractions++;}
 return{fullWindowPhase:fullWindowPhase(),literalTargets:tests,ordinaryMarksDecoded:decoded,fivePhysicalWindows:true,partialSignatures:phaseTests,protectedPositions:populated9,prefixIdentities:initialRun,nonzeroNineDenominatorResidues:fractions,minimalTwelveBitWordPopulation:min};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
