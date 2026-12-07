import {integralSignedWordCounts} from './signed-integral-word-counts.mjs';
function mat(a,b){return [a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]}function R(t){return [1n,BigInt(t),0n,1n]}function L(t){return [1n,0n,BigInt(t),1n]}const Id=R(0),B=mat(R(3),L(3)),si=[0n,1n,-1n,0n];function pw(A,k){let o=Id;for(let i=0;i<k;i++)o=mat(o,A);return o;}
function exactProjectiveLength(W) {
 let [a,b,c,d]=W;
 for(let l=0;l<2;l++){
  for(let r=0;r<2;r++){
   if([a,b,c,d].every(v=>v>=0n)||[a,b,c,d].every(v=>v<=0n)){
    if(a+b+c+d<0n)[a,b,c,d]=[-a,-b,-c,-d];
    let core=0n,first=null,last=null;
    while(a!==1n||b!==0n||c!==0n||d!==1n){
     let lower,k;
     if(b>=a&&d>=c){lower=false;k=a===0n?d/c:c===0n?b/a:(b/a<d/c?b/a:d/c);b-=k*a;d-=k*c;}
     else if(a>=b&&c>=d){lower=true;k=b===0n?c/d:d===0n?a/b:(a/b<c/d?a/b:c/d);a-=k*b;c-=k*d;}
     else throw Error('non-unimodular positive matrix');
     if(k<=0n)throw Error('empty run');core+=k+(lower?2n:0n);if(last===null)last=lower;first=lower;
    }
    if(last===null)return l===r?0:1;
    return Number(core)+l*(first?-1:1)+r*(last?-1:1);
   }
   [a,b,c,d]=[b,-a,d,-c];
  }
  [a,b,c,d]=[-c,-d,a,b];
 }
 throw Error('no positive chart');
}
function verifyLiftFamily(j) {
 const bi=[1n,-3n,-3n,10n],nMat=pw(B,j),n=nMat[0]+nMat[2],k=(n-1n)/3n;
 const power=k=>pw(k>=0?B:bi,Math.abs(k));
 const seen=new Set;let signed=0n,projective=0n;
 function check(W){
   if(W[0]*W[3]-W[1]*W[2]!==1n||W.some((x,i)=>(x%n+n)%n!==[1n,k,0n,1n][i]))throw Error('signed residue');
   if(exactProjectiveLength(W)!==16*j+1)throw Error('exact marked length');
   const count=integralSignedWordCounts(W.map(Number));if(count.h!==16*j+1)throw Error('signed height');signed+=count.signed;projective+=count.projective;
   const key=W.join(',');if(seen.has(key))throw Error('duplicate lift');seen.add(key);
 }
 for(let i=0;i<=j-1;i++){
   const P=[power(j-2-i),R(4),L(2),power(j-1),R(2),L(4),power(i)].reduce(mat);
   const W=[L(4),P,R(1),L(1),si].reduce(mat);
   for(let r=i===j-1?1:0;r<=2;r++){
     const V=[R(-r),W,R(r)].reduce(mat);
     check(V);check([V[3],V[1],V[2],V[0]]);
   }
 }
 if(seen.size!==6*j-2)throw Error('lift count');
 if(signed!==BigInt(15*j-7)*(2n**BigInt(4*j))||projective!==BigInt(16*j-10))throw Error("symbolic geodesic count");return {j,signed:String(signed),projective:String(projective)};
}
for(let j=2;j<=7;j++)console.log(JSON.stringify(verifyLiftFamily(j)));
const w=[-4401,-1799,-3124,-1277],s=integralSignedWordCounts(w);if(s.h!==31||s.signed!==128n||s.projective!==1n)throw Error('shorter second level');
