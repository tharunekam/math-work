function rejectFlex(p,r,N=210768){
 const mod=x=>(x%p+p)%p,A=mod(6*(r%p)*(r%p)-2),n=N%p;
 // Infinity: j nonzero, z/j=A must be a root of t^3+2.
 if(mod(A*A*A+2)===0)return false;
 const by=Array.from({length:p},()=>[]);
 for(let z=0;z<p;z++)by[mod(z*z*z-z)].push(z);
 for(let j=0;j<p;j++)for(const z of by[mod(n-2*j*j*j-A*j)]){
   if(mod(6*A*j*j*z-6*j*z*z-18*n*j*z-2*j-A*A*z)===0)return false;
 }
 return true;
}
const rows=[];
for(let r=0;r<=100;r++){
 let found=false;
 for(let p=5;p<=59;p++){
   let prime=true;for(let d=2;d*d<=p;d++)if(p%d===0)prime=false;
   if(prime&&rejectFlex(p,r)){rows.push([r,p]);found=true;break;}
 }
 if(!found)throw Error("missing projective obstruction for r="+r);
}
console.log(JSON.stringify({target:210768,rows},null,2));
