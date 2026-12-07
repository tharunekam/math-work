const N=210768;
const bad=[];
for(let p=5;p<=64;p++){
  let prime=true;
  for(let d=2;d*d<=p;d++)if(p%d===0)prime=false;
  if(prime && !Array.from({length:p},(_,z)=>(z*z*z-z-N)%p).includes(0))bad.push(p);
}
const allowed=[],excluded=[];
for(let j=-64;j<=64;j++)if(j){
  const admissible=bad.every(p=>j%p!==0),m=24*Math.abs(j),A=N-2*j*(j*j-1);
  let residue=false;
  for(let z=1;z<m;z+=2)if((A-z*z*z+z-(j%2?0:6*j))%m===0)residue=true;
  if(admissible!==residue)throw Error("mismatch at j="+j);
  (admissible?allowed:excluded).push(j);
}
console.log(JSON.stringify({target:N,bad,allowed,excluded},null,2));
