'use strict';
const D=721n, B=-432n*D*D, mult=4n**6n, scale=2n*100000n*mult;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function reduced(a,b){const g=gcd(a,b);return [a/g,b/g];}
function heightBits(x0){
 let a=x0,b=1n;
 for(let j=0;j<6;j++){
  const A=a**3n,C=B*b**3n;
  [a,b]=reduced(a*(A-8n*C),4n*b*(A+C));
 }
 if(a<=0n||b<=0n)throw Error('coordinate');
 return (a>b?a:b).toString(2).length;
}
function interval(t){
 // Units are 1/scale. The logarithm of a t-bit integer is in
 // [(t-1)log(2),t log(2)). Use -0.28 < h/2 - hhat < 4.
 return [(BigInt(t)-1n)*69314n-800000n,BigInt(t)*69315n+56000n];
}
function main(){
 const pairs=[[2n,9n],[15n,16n]],pts=pairs.map(([x,y])=>{
  if(y**3n-x**3n!==D)throw Error('pair');
  const X=12n*D/(y-x),Y=36n*D*(y+x)/(y-x);
  if(X*(y-x)!==12n*D||Y*(y-x)!==36n*D*(y+x)||Y*Y!==X**3n+B)throw Error('coordinate');
  return [X,Y];});
 const [[x,y],[u,v]]=pts,s=(v-y)/(u-x);
 if(s*(u-x)!==v-y)throw Error('slope');const sum=s*s-x-u;
 const xs=[x,u,sum],bits=xs.map(heightBits),raw=bits.map(interval);
 const target=[[734,736],[935,937],[1333,1335]];
 for(let i=0;i<3;i++)if(raw[i][0]*1000n<=BigInt(target[i][0])*scale ||
                           raw[i][1]*1000n>=BigInt(target[i][1])*scale)throw Error('coarse height');
 const cross=[raw[2][0]-raw[0][1]-raw[1][1],raw[2][1]-raw[0][0]-raw[1][0]];
 if(cross[0]*1000n<=-170n*2n*scale||cross[1]*1000n>=170n*2n*scale)throw Error('cross term');
 // Principal minors of G-5I/8 are positive, using integer thousandths.
 if((734n-625n)*(935n-625n)<=170n**2n)throw Error('eigenvalue');
 if(-B>=2n**28n||12n*D>=9n*2n**10n)throw Error('log bounds');
 return {curve_B:String(B),x_P_Q_PplusQ:xs.map(String),chord_slope:String(s),
   doublings:6,terminal_bit_lengths:bits,canonical_height_interval_scale:String(scale),
   canonical_height_intervals:raw.map(t=>t.map(String)),coarse_height_thousandths:target,
   inner_product_magnitude_upper:'17/100',smallest_eigenvalue_strictly_greater_than:'5/8',
   denominator_bound:'log q > (5/4)(M-1)^2 - 10'};
}

console.log(JSON.stringify(main(),null,2));
