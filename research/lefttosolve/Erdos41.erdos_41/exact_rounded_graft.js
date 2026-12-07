'use strict';
// Rational input and all physical arithmetic are exact integers.
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a<0n?-a:a;}
function mod(a,n){return (a%n+n)%n;}
function floorDiv(a,b){return (a-mod(a,b))/b;}
function inverse(a,n){
  if(n===1n)return 0n;
  let r=a,s=n,x=1n,y=0n;
  while(s){const t=r/s;[r,s]=[s,r-t*s];[x,y]=[y,x-t*y];}
  if(r!==1n)throw Error('unreduced slope');
  return mod(x,n);
}
function eachMultiset(a,k,callback){
  const chosen=[];
  function visit(i,left,total){
    if(left===0){callback(total,chosen);return;}
    for(let j=i;j<a.length;j++){chosen.push(a[j]);visit(j,left-1,total+a[j]);chosen.pop();}
  }
  visit(0,k,0n);
}
function isBh(a,h){
  const seen=new Set();let pass=true;
  eachMultiset(a,h,s=>{if(seen.has(s))pass=false;seen.add(s);});
  return pass;
}
function analyze(seed,h,P,Q) {
  seed=seed.map(BigInt);let p=BigInt(P),q=BigInt(Q);
  if(!Number.isSafeInteger(h)||h<2||p<q||q<=0n||!seed.length||
      seed.some((x,i)=>x<0n||(i>0&&x<=seed[i-1]))||!isBh(seed,h))throw Error('invalid seed or slope');
  const g=gcd(p,q);p/=g;q/=g;
  const shift=BigInt(h+1)*(seed.at(-1)+1n),tags=[];
  for(let k=1;k<=h;k++)eachMultiset(seed,h-k,(s,row)=>{
    tags.push({k,s:s+BigInt(k)*shift,old:row.slice()});
  });
  for(const left of tags)for(const right of tags){
    const offset=q*(left.s-right.s);
    const lo=-floorDiv(BigInt(right.k)*(q-1n)+offset,p);
    const hi=floorDiv(BigInt(left.k)*(q-1n)-offset,p);
    if(lo>hi||(lo===0n&&hi===0n))continue;
    const z=lo!==0n?lo:hi, e=offset+p*z, d=left.k+right.k;
    const signs=Array.from({length:d},(_,i)=>i<left.k?1n:-1n);
    const residues=Array(d).fill(0n);
    let remain=e<0n?-e:e;
    for(let i=0;i<d;i++)if((e<0n)===(signs[i]<0n)){
      const pick=remain<q?remain:q-1n;residues[i]=pick;remain-=pick;
    }
    if(remain!==0n)throw Error('signed residue range');
    const inv=inverse(p,q);
    const low=residues.slice(0,-1).map(r=>mod(inv*r,q));
    low.push(low.reduce((s,a,i)=>s+signs[i]*a,-z));
    const base=BigInt(4*h+1);
    const leading=[base**BigInt(d-2)];
    for(let i=1;i<d-1;i++)leading.push(base**BigInt(i-1));
    leading.push(leading.reduce((s,v,i)=>s+signs[i]*v,0n));
    const radius=low.reduce((m,a)=>{const b=a<0n?-a:a;return b>m?b:m;},0n);
    const scale=BigInt(2*h+1)*(radius+1n);
    const sites=low.map((s,i)=>q*scale*leading[i]+s), donor=[0n,...sites];
    const move=x=>shift+p*x/q;
    const first=[...left.old,...sites.slice(0,left.k).map(move)];
    const second=[...right.old,...sites.slice(left.k).map(move)];
    const total=a=>a.reduce((s,v)=>s+v,0n);
    if(!isBh(donor,h)||new Set(donor).size!==d+1||sites.some(x=>x<=0n)||
       total(first)!==total(second)||first.length!==h||second.length!==h)throw Error('bad synthesized witness');
    return {safe:false,p,q,shift,k:left.k,l:right.k,z,donor,first,second};
  }
  return {safe:true,p,q,shift};
}
if(typeof module!=='undefined'&&require.main===module){
  const [h,p,q,seed]=process.argv.slice(2);
  if(!seed)throw Error('usage: node exact_rounded_graft.js order numerator denominator comma-separated-seed');
  console.log(JSON.stringify(analyze(seed.split(','),Number(h),p,q),(_k,x)=>typeof x==='bigint'?String(x):x,2));
}
if(typeof module!=='undefined')module.exports={analyze,isBh};
