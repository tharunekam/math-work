function check(condition, message) {
  if (!condition) throw new Error(message);
}
function gcd(a,b) {
  while (b) [a,b] = [b,a%b];
  return a;
}
function integerModel(a,v,h,sign) {
  const slope = (a+sign*v)*h/v;
  const intercept = -2n*((a*a-v*v)*h/v-v);
  const tail = (h+1n)*v*v;
  const middle = -2n*a*h;
  const scale = 8n*v*(h+1n);
  return [scale*slope*h, scale*(slope*middle+intercept*h),
          scale*(slope*tail+intercept*middle), scale*intercept*tail];
}
function verifyModels() {
  let models=0, points=0;
  for (let v=1n;v<=12n;v++) for (let a=v+1n;a<=3n*v;a++) {
    if (gcd(a,v)!==1n) continue;
    for (let h=v;h<=12n*v;h+=v) for (const sign of [-1n,1n]) {
      const [l,b,c,d]=integerModel(a,v,h,sign);
      const A=27n*(3n*l*c-b*b);
      const B=27n*(2n*b**3n-9n*l*b*c+27n*l*l*d);
      check(4n*A**3n+27n*B*B!==0n,'singular short equation');
      models++;
      for (let X=-15n;X<=15n;X++){
        const cubic=((l*X+b)*X+c)*X+d;
        const twoVf=(a+sign*v)*h*X/v-2n*((a*a-v*v)*h/v-v);
        const v2Q=h*X*X-2n*a*h*X+(h+1n)*v*v;
        check(cubic===8n*v*(h+1n)*twoVf*v2Q,'factor conversion');
        const U=9n*l*X+3n*b;
        check(729n*l*l*cubic===U**3n+A*U+B,'short model conversion');
        points++;
      }
    }
  }
  return {models,points};
}
function verifyFlagship() {
  const solution=[];
  for(let u=0n;u<=10000n;u++){
    const t=u*u,v2=2n*t+7n,twiceD2=t*t+8n*t+9n;
    check(2n*twiceD2-t*v2===9n*t+18n,'square difference');
    check(9n*(t+1n)**2n-4n*t*v2===(t-1n)*(t-9n),'lower gap');
    check(64n*t*v2-(9n*t+2n)**2n===47n*t*t+412n*t-4n,'upper gap');
    if(u>3n){
      check((t-1n)*(t-9n)>0n && 47n*t*t+412n*t-4n>0n,'strict gap');
      continue;
    }
    for(let v=0n;v<=5n;v++) for(let D=0n;D<=9n;D++) {
      if(v*v===v2 && 2n*D*D===twiceD2) solution.push([Number(u),Number(v),Number(D),Number((t+7n)/2n)]);
    }
  }
  check(JSON.stringify(solution)===JSON.stringify([[1,3,3,4],[3,5,9,8]]),'short interval');
  // The orbit maps (3,-1) forward to (5,3), and back to (13,-9).
  for (const [S,D] of [[3*3-4,2*3-3],[3*3+4,-2*3-3]]) {
    check(2*D*D-S*S===-7 && [4,8].includes((S+3)/2),'orbit anchor');
    const xPlus=(S-5)/8, xMinus=(S-1)/4;
    const P=S-D, next=S+D;
    const marked=new Set([1,P*P/4-1,next*next/4-1,P*next/4-3]);
    check([xPlus,xMinus].every(x=>x<=0 || marked.has(x)),'duplicate mark');
  }
  return solution;
}
const receipt={...verifyModels(),gapChecks:10001,flagship:verifyFlagship()};
console.log(JSON.stringify(receipt));
