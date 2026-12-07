'use strict';
function quotientSearch(radix,degree,budget=0,limit=Infinity) {
 const p=1000003, counts=Array(degree+1).fill(0),a=[1],t=[1],q=[1],log=[0],odd=Array(degree+1).fill(0);odd[0]=1;
 for(let k=1;k<=9;k++)for(let m=k;m<=degree;m++)odd[m]=(odd[m]+odd[m-k])%2;
 const terms=[];for(let n=1;n<=degree;n++){const powers=[];let k=n,v=1;while(k){const digit=k%radix;if(digit)powers.push(digit*v);k=Math.floor(k/radix);v*=radix;}terms[n]=powers;}
 const witness=[];let seen=0,complete=true;
 function walk(n,left){if(++seen>limit){complete=false;return}counts[n-1]++;if(!witness[n-1])witness[n-1]=[a.slice(0,n),t.slice(0,n)];if(n>degree)return;
  let convolution=0,older=0;for(let j=1;j<n;j++){convolution+=a[j]*q[n-j];older+=log[j]*q[n-j];}convolution%=p;older%=p;
  const powers=terms[n],free=powers.length===1;
  // A defect changes the relation with the least significant nonzero digit.
  const forced=free?1:a[powers[0]]*a[n-powers[0]];
  for(const s of (n===1?[1]:[-1,1])){let loss=(!free&&s!==forced)?1:0;if(loss>left)continue;a[n]=s;
   for(const z of (odd[n]?[1,-1]:[0])){t[n]=z;q[n]=(z-s-convolution)%p;log[n]=(n*q[n]-older)%p;
    if(n%2&&n%3&&n%5&&n%7&&log[n]!==0)continue;walk(n+1,left-loss);if(!complete)return;
   }
  }
 }
 walk(1,budget);let last=counts.findIndex(v=>!v);last=last===-1?degree:last-1;return{radix,degree,budget,p,complete,visits:seen,last,levels:counts,witness:witness[last]};
}
module.exports = {quotientSearch};
