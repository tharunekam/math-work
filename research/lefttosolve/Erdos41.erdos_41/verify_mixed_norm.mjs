// Mixed parameter example in F_7[z]/(z^3-2), with t chosen from the seven prime-field elements.
const mod=x=>(x%7+7)%7;
const add=(a,b)=>a.map((x,i)=>mod(x+b[i]));
const scale=(a,b)=>a.map(x=>mod(x*b));
const eq=(a,b)=>a.every((x,i)=>x===b[i]);
const sub=(a,b)=>add(a,scale(b,-1));
const scalar=n=>[mod(n),0,0];
const frob=a=>[a[0],mod(4*a[1]),mod(2*a[2])];
function need(test,label){if(!test)throw Error(label);}
const theta=[0,4,1],lambda=4;
for(let k=0;k<7;k++)need(mod(k**3)!==2,'old cubic irreducibility');
let roots=0;
for(let i=0;i<7;i++)for(let j=0;j<7;j++)for(let k=0;k<7;k++){
  let y=[i,j,k];
  if(eq(sub(frob(y),scale(y,4)),theta))roots++;
}
need(roots===0,'Artin-Schreier trace');
let delta=scalar(0),multiplier=1;
// X^(7^k)=m_k X+d_k, with X^7=4X+theta.
for(let k=0;k<7;k++){
  delta=add(scale(theta,multiplier),frob(delta));
  multiplier=mod(4*multiplier);
}
need(multiplier===lambda && (delta[1]||delta[2]),'outside the base field');
let quadruples=0,coincidences=0;
for(let s=0;s<7;s++)for(let t=0;t<7;t++)if(s!==t){
  for(let u=0;u<7;u++)for(let v=0;v<7;v++)if(u!==v){
    // (lambda X+delta+t)(X+u)=(lambda X+delta+s)(X+v);
    // the quadratic terms cancel, and coefficients of X and 1 suffice.
    const linear=mod(lambda*u+t-lambda*v-s)===0;
    const constant=eq(scale(add(delta,scalar(t)),u),scale(add(delta,scalar(s)),v));
    if(linear&&constant)coincidences++;
    quadruples++;
  }
}
need(quadruples===1764&&coincidences===0,'mixed Frobenius equality');
console.log(JSON.stringify({old_field:'F7[z]/(z^3-2)',theta:'4z+z^2',root_polynomial:'X^7-4X-theta',
  roots_in_old_field:roots,relative_frobenius_power:7**7,relative_frobenius_multiplier:multiplier,
  relative_frobenius_offset_coefficients:delta,nondegenerate_ordered_quadruples:quadruples,
  matching_frobenius_ratios:coincidences},null,2));
