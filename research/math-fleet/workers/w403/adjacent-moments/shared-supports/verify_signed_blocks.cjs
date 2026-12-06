"use strict";
function check(ok,label){if(!ok)throw Error(label);}
function abs(n){return n<0n?-n:n;}
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function rat(n,d=1n){if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return [n/g,d/g];}
function plus([a,b],[c,d]){return rat(a*d+c*b,b*d);}
function minus([a,b],[c,d]){return rat(a*d-c*b,b*d);}
function times([a,b],[c,d]){return rat(a*c,b*d);}
function div([a,b],[c,d]){return rat(a*d,b*c);}
function power([a,b],g){return rat(a**g,b**g);}
function le([a,b],[c,d]){return a*d<=c*b;}
function norm(order,es){
  const n=es.length,d=order-BigInt(n)+1n;
  let ff=1n,ww=1n;
  let row=Array(n+1).fill(1n),r=[0n,1n];
  for(let j=0;j<n;++j){
    const w=1n<<BigInt(es[j]);r=plus(r,[1n,w]);ww*=w;ff*=d+BigInt(j);
    row=row.slice(0,-1).map((x,i)=>x+(d+BigInt(i))*w*row[i+1]);
  }return [rat(row[0],ff*ww),r];
}
function main(){
  const sets=[[1,2,4,8],[1,3,5,9,15],[2,3,4,12,18],[2,5,6,8,23,40],[4,5,7],[4,9,15,17,21]];
  let expansions=0,periods=0;
  for(const gb of [2,4,6,12,20])for(const b of [24,48,92])for(let i=0;i<sets.length;++i){
    const g=BigInt(gb),p=(1n<<BigInt(b))+1n+2n*BigInt(i),q=p+g;
    const [A,s]=norm(p,sets[i]),[B,t]=norm(q,sets[i^1]);
    let P=1n;for(let j=1n;j<=g;++j)P*=p+j;
    const K=times([P,1n],div(B,A)), D=minus(s,t);
    const center=minus(plus([p,1n],[g+1n,2n]),div(D,[g,1n]));
    const tolerance=[4n*(g+1n)**3n,p];
    check(le(power(minus(center,tolerance),g),K)&&le(K,power(plus(center,tolerance),g)),"first-order sign and coefficient");
    ++expansions;
  }
  for(let l=1;l<=5;++l)for(let mask=0;mask<3**l;++mask){
    let n=mask,w=0n;
    const pat=[];
    for(let j=0;j<l;++j){const a=(n%3)-1;n=Math.floor(n/3);pat.push(a);w=2n*w+BigInt(a);}
    for(const u of [0,2,7])for(const len of [l,2*l+1,5*l-1]){
      const end=u+len+9,den=1n<<BigInt(end), q=(1n<<BigInt(l))-1n;
      let trueNum=0n,pre=0n;
      for(let i=1;i<=end;++i){
        const digit=i<=u?(i+mask)%3-1:i<=u+len?pat[(i-u-1)%l]:(2*i+mask)%3-1;
        trueNum=2n*trueNum+BigInt(digit);if(i<=u)pre=2n*pre+BigInt(digit);
      }
      const pred=rat(pre*q+w,(1n<<BigInt(u))*q);
      const err=minus(rat(trueNum,den),pred);
      check(abs(err[0])*(1n<<BigInt(u+len))<=2n*err[1],"periodic continuation");
      ++periods;
    }
  }
  return {firstOrderExactPowerChecks:expansions,periodicContinuationChecks:periods,
    terminalGaps:[2,4,6,12,20],orderBinaryScales:[24,48,92],periods:[1,2,3,4,5]};
}
if(!module.parent)process.stdout.write(JSON.stringify(main(),null,2)+"\n");
