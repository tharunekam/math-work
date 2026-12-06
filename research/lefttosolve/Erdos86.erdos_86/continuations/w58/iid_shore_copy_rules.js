// node iid_shore_copy_rules.js
'use strict';
const assert=(b)=>{if(!b)throw Error('check failed');};
const result={};
const vec=(n,b)=>Array.from({length:4},(_,i)=>Math.floor(n/b**i)%b);
let checked=0,strict=0;
for(let ai=0;ai<81;ai++)for(let bi=0;bi<81;bi++){
  const a=vec(ai,3),b=vec(bi,3),h=a.map((x,t)=>Math.min(x,b[t]));let alt=0,same=0;
  for(let u=0;u<2;u++)for(let v=0;v<2;v++)for(let w=0;w<2;w++)for(let z=0;z<2;z++){
    const sites=[2*u+w,2*v+w,2*v+z,2*u+z];
    alt+=a[sites[0]]*b[sites[1]]*a[sites[2]]*b[sites[3]];
    same+=sites.reduce((c,t)=>c*h[t],1);
  }
  const prod=a.reduce((c,x,t)=>c+x*b[t],0);
  // Probability of the alternating event is alt/256; product-mass bound is (prod/16)^4.
  assert(alt>=same && same*256>=prod**4);
  if(alt>same)strict++;checked++;
}
result.localLabelKernels={checked,strict};
function oneRule(weights){
  const den=weights.reduce((a,b)=>a+b,0), sum=weights.reduce((a,c,w)=>a+c*vec(w,2).reduce((u,v)=>u+v,0),0);
  const num=sum/4;assert(Number.isInteger(num));
  let valid=0,strict=0,positive=0;const equality=[];
  for(let rule=0;rule<16;rule++){
    const accept=t=>(rule>>t)&1;let hit=0;
    for(let x=0;x<16;x++)for(let y=0;y<16;y++){
      let ok=1;for(let t=0;t<4;t++)ok*=accept(((x>>t)&1)+2*((y>>t)&1));
      hit+=weights[x]*weights[y]*ok;
    }
    const mass=accept(0)*(den-num)**2+(accept(1)+accept(2))*num*(den-num)+accept(3)*num**2;
    if(hit){positive++;continue;}
    valid++;assert(mass<=num*den);if(mass===num*den)equality.push(rule);else strict++;
  }
  assert(equality.join(',')==='10,12');return {num,den,valid,strict,positive,equality};
}
const w=(pairs)=>{const a=Array(16).fill(0);for(const [ws,p] of pairs)for(const x of ws)a[x]=p;return a;};
result.singleTableLaws=[
  oneRule(w([[[0],1],[[1,2,4,8],1],[[7,11,13,14],2]])),
  oneRule(w([[[0],1],[[5,10],1],[[7,11,13,14],1]])),
  oneRule(w([[[0],2],[[5,10],1],[[7,11,13,14],1]])),
  oneRule(w([[[0],2],[[1,2,4,8],1],[[7,11,13,14],3]]))];
let maps=0,conditioned=0,zero=0,nonconstant=0;
for(let a=0;a<16;a++)for(let b=0;b<16;b++)for(let c=0;c<16;c++){
  const fields=[a,b,c],hist=[0,0];let minority=0,d=0;
  const read=(f,u,w)=>(f>>(2*u+w))&1;
  for(const f of fields){const cnt=vec(f,2).reduce((u,v)=>u+v,0);minority+=Math.min(cnt,4-cnt);hist[0]+=4-cnt;hist[1]+=cnt;}
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)
    for(let u=0;u<2;u++)for(let v=0;v<2;v++)for(let w=0;w<2;w++)for(let z=0;z<2;z++){
      const p=[read(fields[i],u,w),read(fields[j],v,w),read(fields[i],v,z),read(fields[j],u,z)];
      d+=Number(p.some(y=>y!==p[0]));conditioned++;
    }
  // d is the unconditioned mixed-square probability times 9*16.
  assert(minority*8<=d);
  assert(Math.min(...hist)*12<=d+36*minority);
  if(!d){assert(!Math.min(...hist));zero++;}else nonconstant++;maps++;
}
result.commonCopyAlignment={maps,conditioned,zero,nonconstant};

let frozenCases=0, fractional=0,exact=0;
function frozen(kernels,scale) {
  const den=scale**4;
  let m=0,actual=0;
  for(let t=0;t<4;t++)m+=kernels.reduce((z,f)=>z*f[t],1);
  for(let u=0;u<2;u++)for(let v=0;v<2;v++)for(let w=0;w<2;w++)for(let z=0;z<2;z++){
    const ix=[2*u+w,2*v+w,2*v+z,2*u+z];
    actual+=kernels.reduce((x,f,k)=>x*f[ix[k]],1);
  }
  // actual/(16 den) >= (m/(4 den))^4; all terms exactly represented here.
  assert(actual*16*den**3>=m**4);
  exact+=Number(actual*16*den**3===m**4);frozenCases++;
}
for(let id=0;id<65536;id++)frozen(Array.from({length:4},(_,j)=>vec((id>>(4*j))&15,2)),1);
for(let j=0;j<3000;j++){
  frozen(Array.from({length:4},(_,i)=>vec((13*j*j+31*i*j+17*i*i+21)%81,3)),2);fractional++;
}
const designs=[];
for(const q of [2,3,5])for(const d of [1,2]){
  const m=q**d, n=q*m;
  const rows=Array.from({length:n},(_,u)=>{const s=Math.floor(u/q),z=u%q,r=[];
    for(let w=0;w<n;w++){
      let a=s,b=Math.floor(w/q),dot=0;for(let j=0;j<d;j++){dot+=(a%q)*(b%q);a=Math.floor(a/q);b=Math.floor(b/q);}
      if(w%q===(z+dot)%q)r.push(w);
    }return r;
  });
  let hom=0;for(const a of rows)for(const b of rows){
    let i=0,j=0,k=0;while(i<a.length && j<b.length){if(a[i]===b[j]){k++;i++;j++;}else if(a[i]<b[j])i++;else j++;}hom+=k*k;
  }
  assert(rows.every(r=>r.length===m));
  assert(hom*q**4*m===n**4*(m+q-1));designs.push({q,d,labels:n,hom});
}
result.frozenComparison={cases:frozenCases,fractional,exact,designs};

function threeWise(n){
  const size=1<<n,all=size-1,lab=[];
  for(let coeff=0;coeff<2*size;coeff++)lab.push(Array.from({length:size},(_,x)=>{
    let s=0,k=0;for(let i=0;i<n;i++){s^=((x&coeff)>>i)&1;k+=(x>>i)&1;}
    return s^((k*(k-1)/2)&1)^(coeff>>n);
  }));
  let triples=0,squares=0,directions=0;
  for(let x=0;x<size;x++)for(let y=0;y<x;y++)for(let z=0;z<y;z++){
    const t=Array(8).fill(0);for(const bits of lab)t[bits[x]+2*bits[y]+4*bits[z]]++;
    assert(t.every(c=>c===size/4));triples++;
  }
  for(const bits of lab)for(let i=0;i<n;i++){
    let count=0;const I=1<<i;for(let x=0;x<size;x++)if(!(x&I)){
      count+=bits[x]^bits[x^I];
      for(let j=i+1;j<n;j++)if(!(x&(1<<j))){const J=1<<j;
        assert((bits[x]^bits[x^I]^bits[x^J]^bits[x^I^J])===1);
        assert((bits[x]^bits[x^I])+(bits[x^J]^bits[x^I^J])===1);
        assert((bits[x]^bits[x^J])+(bits[x^I]^bits[x^I^J])===1);squares++;
      }
    }
    assert(count===size/4);directions++;
  }
  return {n,triples,squares,directions};
}
result.threeWise=[2,3,4,5].map(threeWise);
console.log(JSON.stringify(result,null,2));
