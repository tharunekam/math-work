function certifiedCircle(g,cn,rn,den,bits=512){
  const c=BigInt(cn),r=BigInt(rn),m=BigInt(den),abs=x=>x<0n?-x:x;
  let a=[BigInt(g.at(-1))],power=1n;
  for(let i=g.length-2;i>=0;i--){power*=m;const b=Array(a.length+1).fill(0n);for(let j=0;j<a.length;j++){b[j]+=c*a[j];b[j+1]+=r*a[j];}b[0]+=BigInt(g[i])*power;a=b;}
  let error=0n,sign=1,count=0;
  function rescale(){let M=a.reduce((v,x)=>abs(x)>v?abs(x):v,0n),e=M.toString(2).length-bits;if(e>0){let u=BigInt(e),d=1n<<u;a=a.map(x=>x>>u);error=((error+d-1n)>>u)+1n;}}
  rescale();
  while(a.length>1){
    const n=a.length-1,lo=a[0],hi=a[n],margin=abs(hi)-abs(lo);
    if(abs(margin)<=2n*error)throw Error('increase precision');
    if(margin>0n)count+=sign;else{count+=sign*(n-1);sign=-sign;}
    const M=a.reduce((v,x)=>abs(x)>v?abs(x):v,0n);
    a=Array.from({length:n},(_,i)=>hi*a[i+1]-lo*a[n-i-1]);
    error=4n*M*error+2n*error*error;rescale();
  }
  if(abs(a[0])<=error)throw Error('increase precision');
  return count;
}
import { readFileSync } from 'node:fs';
import { deepStrictEqual as eq } from 'node:assert';
const read=name=>readFileSync(new URL(name,import.meta.url),'utf8');
const rows=JSON.parse(read('./critical-input.json'));
const checks=read('./schur-disks.csv').trim().split('\n').slice(1);
eq(rows.length,checks.length);
for(const [i,[n,g]] of rows.entries()){
  const result=[n];
  for(const r of [10,15,20,25,30,40]){
    let count;
    for(const precision of [512,1024,2048,4096,8192]){
      try{count=certifiedCircle(g,62,r,100,precision);break;}
      catch(e){if(e.message!=='increase precision')throw e;}
    }
    if(count===undefined)throw Error('indeterminate at level '+n+' radius '+r);
    result.push(count);
  }
  eq(result.join(','),checks[i]);
}
console.log(rows.length*6+' exact Schur circle counts');
