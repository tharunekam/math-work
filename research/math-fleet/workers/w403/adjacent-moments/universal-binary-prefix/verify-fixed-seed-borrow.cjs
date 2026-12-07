'use strict';
function seedChecks(){
function fact(j){let a=1n;for(let i=1;i<=j;i++)a*=BigInt(i);return a}
function series(marks,Q,d){let A=Array.from({length:Q+1},()=>Array(Q+1).fill(0n));A[0][0]=1n;for(let [v,a]of marks){for(let z=Q;z>=v;z--)for(let j=Math.min(Q,z);j>=1;j--)A[z][j]+=a*A[z-v][j-1];}return A.map(row=>row.reduce((v,e,j)=>v+e*fact(d-1+j)/fact(d-1),0n));}
 const hist={},examples={};let seeds=0;for(let mask=1;mask<4096;mask+=2){let T=[];for(let i=0;i<12;i++)if((mask>>i)&1)T.push([1,1n<<BigInt(i)]);let n=T.length,P=series(T,2*n,3),S=[],L=0;
 for(let h=1;h<=2*n;h++){let a=P[h]-series(S,h,1)[h];if(a<0n){L=h;break;}let b=a,i=0n;while(b){if(b&1n)S.push([h,1n<<i]);b>>=1n;i++;}let Q=series(S,h,1);for(let j=0;j<=h;j++)if(Q[j]!==P[j])throw Error('fixed seed coefficient');}
 if(L<2||L>2*n)throw Error('no forced borrow');hist[L]=(hist[L]||0)+1;examples[L]??=mask;seeds++;}
 return{seeds,modulus:4096,histogram:hist,firstOddMaskAtEachOrder:examples};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(seedChecks(),null,2));
