'use strict';
// node moment_coset_completion_loci.js
function inspect(p,m,kind) {
  const z=v=>((v%p)+p)%p, d=3;
  const [h,k,l]=({generic:[2,17,23],horizontal:[0,2,3],reflected:[-d,-d*d,-(d**3)],doubled:[2*d,2*d*d,2*d**3]})[kind].map(z);
  const inv=Array(p).fill(0),sqrt=Array(p).fill(-1);inv[1]=1;
  for(let a=2;a<p;a++)inv[a]=z(-Math.floor(p/a)*inv[p%a]);
  for(let a=0;a<p;a++)sqrt[z(a*a)]=a;
  let cls;
  for(let g=2;g<p;g++) {
    const c=Array(p).fill(-1);let a=1,n=0;
    do{c[a]=n%m;a=z(a*g);n++;}while(a!==1);
    if(n===p-1){cls=c;break;}
  }
  const u=z(z(h*h-k)*inv[2]),v=z(z(h**3-3*h*k+2*l)*inv[6]);
  const B=z(u-h*h), D=z(h**3-2*h*u+v), patterns=new Set();
  let tested=0,ordered=0;
  for(let a=1;a<p;a++)for(let e=1;e<p;e++){
    const den=z(a*e-h*(a+e)-B);if(!den)continue;
    const f=z(z(h*a*e+B*(a+e)+D)*inv[den]);
    if(!f || a===e || a===f || e===f)continue;
    const sum=z(a+e+f-h),prod=z(a*e+a*f+e*f-h*sum-u);
    const disc=z(sum*sum-4*prod);tested++;
    if(!disc || sqrt[disc]<0)continue;
    const b=z((sum+sqrt[disc])*inv[2]),c=z(sum-b);
    if(!b||!c||new Set([a,e,f,b,c]).size<5)continue;
    if(z(a+e+f-b-c)!==h||z(a*a+e*e+f*f-b*b-c*c)!==k||z(a**3+e**3+f**3-b**3-c**3)!==l)throw Error('moment identity');
    patterns.add([cls[a],cls[e],cls[f],cls[b],cls[c]].join(','));
    patterns.add([cls[a],cls[e],cls[f],cls[c],cls[b]].join(','));
    ordered+=2;
  }
  return {p,m,kind,w:[h,k,l],tested,ordered,observed_class_patterns:patterns.size,possible_class_patterns:m**5};
}
function run(){const out=[];for(const [p,m] of [[101,2],[193,3],[257,4],[397,3],[401,4],[601,2],[607,3],[1009,4]])for(const kind of ['generic','horizontal','reflected','doubled'])out.push(inspect(p,m,kind));return out;}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
