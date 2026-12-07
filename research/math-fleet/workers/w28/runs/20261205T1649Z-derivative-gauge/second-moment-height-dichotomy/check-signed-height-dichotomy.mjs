// Run with Node >=18. All arithmetic deciding a check is integral.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function F(n,d=1){n=BigInt(n);d=BigInt(d);if(d<0){n=-n;d=-d;}const g=gcd(n,d);return [n/g,d/g];}
const plus=([a,b],[c,d])=>F(a*d+b*c,b*d);
const minus=([a,b],[c,d])=>F(a*d-b*c,b*d);
const times=([a,b],[c,d])=>F(a*c,b*d);
const pow=([n,d],k)=>[n**BigInt(k),d**BigInt(k)];
const div=([n,d],[a,b])=>F(n*b,d*a);
const nonpos=([n])=>n<=0n;
const same=(a,b)=>minus(a,b)[0]===0n;
const str=([n,d])=>String(n)+'/'+String(d);
function certificate(n,L,budget){
 let k=Math.max(3,2*budget*(1+L)-1);
 while(2n*BigInt(n*2*budget)*7n**BigInt(k+2)>10n**BigInt(k+2))k++;
 const q=BigInt(k+1), ten=10n**BigInt(k+2),num=BigInt(L+1)*ten+BigInt(2*n)*7n**BigInt(k+2)*q,den=q*ten;
 if(num*BigInt(budget)>den)throw Error('row budget');
 return {offset_lower_power_of_two:n,model_multiplier:L,budget:'1/'+budget,k,upper_millionths:String((num*1000000n+den-1n)/den)};
}
const c=F(1,4);
function layer(rows,k){
 const g=h=>div(pow(h,k),plus(h,c));
 let weighted=F(0),integrated=F(0),previous=F(0);
 for(const [h,w] of rows)weighted=plus(weighted,times(pow(h,k),w));
 for(const [h] of rows){
  let tail=F(0);
  for(const [height,w] of rows)if(!nonpos(minus(height,previous)))tail=plus(tail,times(plus(height,c),w));
  integrated=plus(integrated,times(minus(g(h),g(previous)),tail));previous=h;
 }
 if(!same(weighted,integrated))throw Error('layer-cake mismatch');
 return str(weighted);
}
const signedRows=[[F(2,3),F(-2,7)],[F(1),F(3,4)],[F(2),F(-1,8)],[F(21,5),F(5,6)],[F(39,2),F(1,91)]];
const boundaries=[];
for(let k=3;k<=15;k++){if((k-1)-(k+1)!==-2)throw Error('boundary tail');boundaries.push(k);}
console.log(JSON.stringify({examples:[[4,2,8],[16,5,20],[64,10,40],[512,30,100]].map(t=>certificate(...t)),signed_layer_checks:[3,7,15].map(k=>({k,total:layer(signedRows,k)})),boundary_degrees:boundaries},null,2));
