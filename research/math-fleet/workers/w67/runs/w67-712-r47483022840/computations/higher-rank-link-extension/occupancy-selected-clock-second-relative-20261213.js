function secondRelativeReplay(exact,full,adapt,overlap,base,mixed,prior,prev,local,baseline){
 function patch(a,b){if(overlap.split(a).length!==2)throw Error("ambiguous second-order patch "+a);overlap=overlap.replace(a,b)}
 patch("add=0n;for(let rec","add=0n,secondGain=0n;for(let rec");
 patch("add+=a;pairEvals++","secondGain+=a*a*(g.pairs-1n)/(2n*g.pairs*S)+add*a/S;add+=a;pairEvals++");
 patch("return add}","return add+secondGain}");
 return new Function(exact+"\nreturn exactRelativeReplay;")()(full,adapt,overlap,base,mixed,prior,prev,local,baseline);
}

function secondRegression(){let checks=0,strict=0;const S=1000n;for(let m=1n;m<=5n;m++)for(let n=1n;n<=5n;n++)for(let a=0n;a<=9n;a++)for(let b=0n;b<=9n;b++){let d=17n, A=m*S*a/d,B=n*S*b/d;let second=A*A*(m-1n)/(2n*m*S)+B*B*(n-1n)/(2n*n*S)+A*B/S;let lo=S+A+B+second, lhs=lo*d**(m+n),rhs=S*(d+a)**m*(d+b)**n;if(lhs>rhs)throw Error("second order bound");checks++;if(second>0n)strict++}return {checks,strict}}
