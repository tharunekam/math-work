function elemAudit(bound=499,N=210768){
 const prime=p=>{for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;},mod=(a,p)=>(a%p+p)%p;
 function pow(a,e,p){let x=1;while(e){if(e%2)x=x*a%p;a=a*a%p;e=Math.floor(e/2);}return x;}
 let tested=0,monics=0,cosets=0;const examples=[];
 for(let p=5;p<=bound;p++)if(prime(p)){
  tested++;const chi=pow(p-3,(p-1)/2,p)===1?1:-1;
  for(let c=1;c<p;c++){
   const fibres=new Uint16Array(p),simple=new Uint8Array(p);
   for(let x=0;x<p;x++){const y=mod(x*x%p*x-c*x,p);fibres[y]++;if(mod(3*x*x-c,p))simple[y]=1;}
   let image=0;for(let y=0;y<p;y++)if(fibres[y]){image++;if(!simple[y])throw Error('no simple preimage');}
   if(image!==(2*p+chi)/3)throw Error('value set size');monics++;
  }
  if(Array.from({length:p},(_,x)=>mod(x*x%p*x-x-N,p)).includes(0))continue;
  if(p%3===2)continue;
  let arr=new Map();for(let i=-1;i<p;i++){const v=i<0?1:mod(i*i%p*i-i+N,p);if(!v)throw Error('unexpected zero');
   const k=pow(v,(p-1)/3,p);arr.set(k,(arr.get(k)||0)+1);}
  const a=[...arr.values()].sort((x,y)=>x-y);
  if(a.length!==3||a.reduce((s,x)=>s+x*x,0)!==(p*p+4*p+1)/3)throw Error('difference-set identity');
  cosets++;if(examples.length<12)examples.push({p,counts:a});
 }
 return{bound,N,primes:tested,distinctCubicValueSets:monics,nontrivialNormCosetChecks:cosets,examples};
}
console.log(JSON.stringify(elemAudit(),null,2));
