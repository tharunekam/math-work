'use strict';
// node vertical_moment_coset_criterion.js
function inspect(p,m,t) {
  const mod=x=>((x%p)+p)%p;
  let cls=null;
  for(let g=2;g<p && cls===null;g++){
    let x=1, k=0;const chart=Array(p).fill(-1);
    do{chart[x]=k%m;x=mod(x*g);k++;}while(x!==1);
    if(k===p-1)cls=chart;
  }
  if(!cls || (p-1)%m || !mod(t))throw Error('prime field and valid index required');
  const root=Array(p).fill(-1), inv=Array(p).fill(0);
  for(let i=0;i<p;i++)root[mod(i*i)]=i;
  inv[1]=1;
  for(let i=2;i<p;i++)inv[i]=mod(-Math.floor(p/i)*inv[p%i]);
  const one=new Set(),two=new Set(),three=new Set(),rationalTwo=new Set();
  let oneRecords=0,twoRecords=0,threeOrdered=0;
  for(let a=1;a<p;a++)for(let e=1;e<p;e++){
    const f=mod(t*inv[mod(a*e)]), sum=mod(a+e+f), pair=mod(a*e+a*f+e*f);
    if(mod(a*e*f)!==mod(t))throw Error('product');
    if(a===e || a===f || e===f)continue;
    if(!pair){
      if(sum){
        if(mod(a**3+e**3+f**3-sum**3-3*t)!==0)throw Error('two old sites');
        two.add([cls[a],cls[e],cls[f],cls[sum]].join(','));
        twoRecords++;
      }else{
        if([a,e,f].some(x=>mod(x**3)!==t))throw Error('pure vertical sites');
        three.add([cls[a],cls[e],cls[f]].sort().join(','));
        threeOrdered++;
      }
    }
    const d=mod(sum*sum-4*pair);
    if(!d || root[d]<0)continue;
    const b=mod((sum+root[d])*inv[2]), c=mod(sum-b);
    if(!b||!c)continue;
    if(new Set([a,e,f,b,c]).size!==5)throw Error('unexpected common site');
    if(mod(a**3+e**3+f**3-b**3-c**3-3*t)!==0)throw Error('one old site');
    for(const [j,k] of [[b,c],[c,b]])one.add([cls[a],cls[e],cls[f],cls[j],cls[k]].join(','));
    oneRecords+=2;
  }
  for(let z=1;z<p-1;z++){
    const w=mod(1+z+z*z);
    if(!w)continue;
    const cube=mod(-t*(1+z)*inv[mod(z*z)]);
    for(let a=1;a<p;a++)if(mod(a**3)===cube){
      const e=mod(a*z), f=mod(-a*z*inv[1+z]), b=mod(a*w*inv[1+z]);
      if(new Set([a,e,f]).size<3)continue;
      rationalTwo.add([cls[a],cls[e],cls[f],cls[b]].join(','));
    }
  }
  if(two.size!==rationalTwo.size || [...two].some(w=>!rationalTwo.has(w)))throw Error('rational parameter mismatch');
  return {p,index:m,t,one_old_ordered:oneRecords,one_signatures:one.size,compatible_one:m**4,
    two_old_ordered:twoRecords,two_signatures:two.size,compatible_two:m**3,
    three_old_ordered:threeOrdered,three_class_multisets:[...three].sort()};
}
function run() {
  const records=[];
  for(const [p,m] of [[193,2],[241,3],[257,4],[397,3],[401,4],[601,2],[607,3],[1009,4],[1201,3]]){
    for(const t of [1,2,7])records.push(inspect(p,m,t));
  }
  return records;
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
