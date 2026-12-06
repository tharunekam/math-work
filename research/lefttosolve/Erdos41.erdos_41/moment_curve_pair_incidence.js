'use strict';

function validate(p,U,V) {
  const mod = n => ((n%p)+p)%p;
  const inv = x => {let t=1;for(let k=0;k<p-2;k++)t=mod(t*x);return t;};
  const sq = new Int32Array(p).fill(-1);
  for(let a=0;a<p;a++)sq[mod(a*a)]=a;
  const c=Array.from({length:p},(_,i)=>[i,i*i%p,i**3%p]);
  const key=a=> (mod(a[0])*p+mod(a[1]))*p+mod(a[2]);
  const W=[0,mod(2*U),mod(-3*V)], triples=new Int32Array(p**3);
  for(let a=0;a<p;a++)for(let b=a;b<p;b++)for(let d=b;d<p;d++)
    triples[key(c[a].map((v,j)=>v+c[b][j]+c[d][j]))]=(a*p+b)*p+d+1;
  const pp=new Uint8Array(p*p),pn=new Uint8Array(p*p);
  let edges=0;
  for(let b=0;b<p;b++)for(let d=b+1;d<p;d++){
    let z=triples[key(W.map((v,j)=>v+c[b][j]+c[d][j]))]-1;if(z<0)continue;
    const g=z%p;z=Math.floor(z/p);const f=z%p,e=Math.floor(z/p);
    if(new Set([b,d,e,f,g]).size!==5)continue;
    edges++;for(const x of [e,f,g])for(const y of [e,f,g])if(x!==y)pp[x*p+y]++;
    for(const x of [e,f,g])for(const y of [b,d])pn[x*p+y]++;
  }
  const P=(a,z,C)=>{const k=mod(z*z+a*a*z+C);return mod(k*k-4*a*a*mod(z*z*z));};
  function test(a,b,kind) {
    let m,D,E,z;
    const C=mod(U*a*a+V*a-U*U);
    if(kind==='++'){m=mod(a+b);D=mod(a*b+U);E=mod(U*m+V);z=D;}
    else {m=mod(b-a);D=mod(a*a-a*b-U);E=mod(-V-U*b-a*D);z=D;}
    const F=mod(mod(m*D+E)**2-4*mod(D*D*D));
    if(a && mod(a*a*F)!==P(a,z,C))throw Error('quartic transform');
    if(!D)return false;
    const last=mod(-E*inv(D)),pairSum=mod(m+last);
    const disc=mod(pairSum*pairSum-4*(D+m*last));
    if(sq[disc]<0)return false;
    const x=mod((pairSum+sq[disc])*inv(2)),y=mod(pairSum-x);
    return new Set([a,b,last,x,y]).size===5;
  }
  for(let a=0;a<p;a++)for(let b=0;b<p;b++){
    if(pp[a*p+b]!==Number(test(a,b,'++'))||pn[a*p+b]!==Number(test(a,b,'+-')))
      throw Error('incidence classification at '+[p,U,V,a,b]);
  }
  return {p,U,V,simple_witnesses:edges,ordered_positive_pairs:pp.reduce((a,b)=>a+b,0),
    ordered_mixed_pairs:pn.reduce((a,b)=>a+b,0),checked_signed_pairs:2*p*p};
}
function run(){let results=[];for(const p of [17,23,31,47,61,97])for(const [u,v] of [[0,1],[1,0],[1,1]])results.push(validate(p,u,v));return results;}
if(typeof module!=='undefined' && require.main===module)console.log(JSON.stringify(run(),null,2));
