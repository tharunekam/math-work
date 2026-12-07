'use strict';

function primeFactors(n) {
  const out=[];
  for(let z=2;z*z<=n;++z)if(n%z===0){out.push(z);while(n%z===0)n/=z;}
  if(n>1)out.push(n);
  return out;
}
function power(x,n,multiply){
  let out=1;
  while(n){if(n%2)out=multiply(out,x);x=multiply(x,x);n=Math.floor(n/2);}
  return out;
}
function generator(order,multiply){
  const factors=primeFactors(order);
  for(let x=2;x<=order;++x)if(factors.every(d=>power(x,order/d,multiply)!==1))return x;
  throw Error('primitive element missing');
}
function testSums(values,h,modulus=0){
  const seen=new Set();
  function visit(k,start,sum){
    if(k===0){const s=modulus?sum%modulus:sum;if(seen.has(s))throw Error('repeated sum');seen.add(s);return;}
    for(let i=start;i<values.length;++i)visit(k-1,i,sum+values[i]);
  }
  visit(h,0,0);return seen.size;
}
function model(p,degree,h,artin=false){
  const q=p**degree,V=q**h-1,R=V/(q-1);
  if(degree!==1&&degree!==2)throw Error('base degree outside finite regression');
  let delta=2;
  if(degree===2)while(Array.from({length:p},(_,i)=>i*i%p).includes(delta))++delta;
  const add=Array.from({length:q},()=>new Uint16Array(q));
  const mul=Array.from({length:q},()=>new Uint16Array(q));
  for(let x=0;x<q;++x)for(let y=0;y<q;++y){
    const a=x%p,b=Math.floor(x/p),c=y%p,d=Math.floor(y/p);
    add[x][y]=(a+c)%p + p*((b+d)%p);
    mul[x][y]=(a*c+delta*b*d)%p+p*((a*d+b*c)%p);
  }
  const a=artin?1:generator(q-1,(u,v)=>mul[u][v]);
  if(artin&&(p!==h||degree%p===0))throw Error("Artin trace condition");
  function multiply(X,Y){
    const U=Array(h),Z=Array(h).fill(0);
    for(let i=0;i<h;++i){U[i]=X%q;X=Math.floor(X/q);}
    for(let j=0;j<h;++j){
      const v=Y%q;Y=Math.floor(Y/q);
      if(v)for(let i=0;i<h;++i){
        const d=i+j,k=d%h;
        let c=mul[v][U[i]];
        if(d>=h){
          if(artin)Z[k+1]=add[Z[k+1]][c];
          c=mul[c][a];
        }
        Z[k]=add[Z[k]][c];
      }
    }
    return Z.reduceRight((ac,b)=>ac*q+b,0);
  }
  const g=generator(V,multiply),logs=new Int32Array(V+1).fill(-1);
  let current=1;
  for(let j=0;j<V;++j){if(logs[current]!==-1)throw Error('short exponent cycle');logs[current]=j;current=multiply(current,g);}
  if(current!==1)throw Error('open exponent cycle');
  const inv=power(a,q-2,(u,v)=>mul[u][v]);
  const exponents=Array.from({length:q},(_,t)=>logs[artin?q+t:1+mul[t][inv]*q**(h-1)]);
  const full=testSums(exponents,h,V);
  const projective=testSums(exponents.map(v=>v%R),h-1,R);
  const chart=new Set(exponents), T=(h-1)*q+h+1,B=(h-1)*T+h*q+h+1;
  const enc=v=>B*(v%R)+T+Math.floor(v/R);
  const palette=new Set(),pairs=Array(p*p).fill(0);
  for(const x of exponents){
    const y=p*x%V;
    if(!chart.has(y))throw Error('missing Frobenius successor');
    if(!x&&!artin)continue;
    const c=Math.floor(p*(x%R)/R),d=Math.floor(p*x/V);
    const label=(B*R-1)*c+(q-1)*d+(p-1)*T;
    if(p*enc(x)-enc(y)!==label)throw Error('radix carry mismatch');
    palette.add(label);++pairs[c*p+d];
  }
  const extensions=[0,1,...exponents.filter(x=>artin||x!==0).map(enc)];
  const extension=testSums(extensions,h);
  return {p,degree,q,h,V,R,mode:artin?"Artin-Schreier":"Kummer",polynomialConstant:a,fieldGenerator:g,full,projective,extension,matched:artin?q:q-1,distinctCarryPairs:palette.size,pairHistogram:pairs};
}
function verify(){return {command:'node verify_frobenius_dilate_peaks.js',cases:[[3,1,2],[3,2,2],[7,1,3],[7,2,3],[13,1,3],[5,1,4],[5,2,4],[3,1,3,true],[3,2,3,true],[5,1,5,true]].map(a=>model(...a))};}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');
