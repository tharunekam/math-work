import {readFileSync} from 'node:fs';

// The exponent prime is odd. The sign unit has trivial image modulo this prime.
// Each independent pair of embedding logarithms certifies that the two supplied
// global units span the FULL unit group modulo ell-th powers.
function singlePrime(field, p, rows, ell, control=false) {
  const mod=(x,m)=>((x%m)+m)%m;
  const pow=(x,k,m)=>{let y=1;while(k){if(k%2)y=y*x%m;x=x*x%m;k=Math.floor(k/2);}return y;};
  const prime=n=>n>=2 && !Array.from({length:Math.max(0,Math.floor(Math.sqrt(n))-1)},(_,i)=>i+2).some(k=>n%k===0);
  const factors=n=>{const out=[];for(let k=2;k*k<=n;k++)if(n%k===0){out.push(k);while(n%k===0)n/=k;}if(n>1)out.push(n);return out;};
  if(!prime(p)||p>=100000||!prime(ell)||ell<=2||(p-1)%ell)throw Error('bad prime input');
  let g=2;while(factors(p-1).some(q=>pow(g,(p-1)/q,p)===1))g++;
  const log=Array(p);for(let v=1,i=0;i<p-1;i++,v=v*g%p)log[v]=i;
  const red=x=>Number((BigInt(x)%BigInt(p)+BigInt(p))%BigInt(p));
  const f=field.F.map(red),L=red(field.L),m=p;
  const form=(s,t)=>{let a=0,v=1;for(let i=0;i<5;i++){a=(a*s+f[i]*v)%p;v=v*t%p;}return a;};
  if(!L||rows.some(z=>z.length!==4||z.some(x=>!Number.isInteger(x)||x<0||x>=p)||z.slice(1).includes(0)))throw Error('bad residue');
  const inverseL=pow(L,p-2,p);
  const derivative=f.slice(0,-1).map((c,i)=>c*(4-i)%p);
  if (new Set(rows.map(r=>r[0])).size!==rows.length) throw Error('duplicate degree-one roots');
  for (const [r] of rows) {
    const root=r*inverseL%p;
    if (form(root,1)!==0 || derivative.reduce((a,c)=>(a*root+c)%p,0)===0) throw Error('incorrect simple-root embedding');
  }
  const A=rows.map(([r,u,v])=>[log[u]%ell,log[v]%ell]);
  let choice=null;
  for(let i=0;i<A.length&&!choice;i++)for(let j=i+1;j<A.length;j++){const det=mod(A[i][0]*A[j][1]-A[i][1]*A[j][0],ell);if(det){choice=[i,j,det];break;}}
  if(!choice)return {saturated:false};
  const [i,j,det]=choice,invDet=pow(det,ell-2,ell);
  const reducedRows=rows.map(row=>row.slice());let H=red(field.h),ctl;
  if(control){
    for(const pair of [[2,1],[1,2],[3,1],[1,0]])if(form(...pair)&&rows.every(([r])=>mod(L*pair[0]-r*pair[1],p)!==0)){ctl=pair;break;}
    if(!ctl)throw Error('could not select positive control');
    H=form(...ctl);
    for(const r of reducedRows){const x=mod(L*ctl[0]-r[0]*ctl[1],p);r[3]=x*pow(pow(r[1],2,p)*pow(r[2],3,p)%p,p-2,p)%p;}
  }
  const ts=new Map();for(let t=1;t<p;t++){const v=pow(t,4,p);if(!ts.has(v))ts.set(v,[]);ts.get(v).push(t);}
  let points=0,matches=0,foundControl=false;
  const relations=[];
  for(let k=0;k<A.length;k++)if(k!==i&&k!==j){
    const lambda=mod((A[k][0]*A[j][1]-A[k][1]*A[j][0])*invDet,ell);
    const mu=mod((A[i][0]*A[k][1]-A[i][1]*A[k][0])*invDet,ell);
    relations.push([k,lambda,mu]);
  }
  const images=[];
  for(let v=0;v<=p;v++){const fval=v===p?f[0]:form(v,1);if(!fval)continue;
    for(const t0 of ts.get(H*pow(fval,p-2,p)%p)||[]){
      const s=v===p?t0:v*t0%p,t=v===p?0:t0;points++;
      const b=reducedRows.map(([r,u,w,alpha])=>{const x=mod(L*s-r*t,p);if(!x)throw Error('expected unit');return mod(log[x]-log[alpha],ell);});
      const e1=mod((b[i]*A[j][1]-b[j]*A[i][1])*invDet,ell),e2=mod((A[i][0]*b[j]-A[j][0]*b[i])*invDet,ell);
      const image=relations.map(([k,l,m])=>mod(b[k]-l*b[i]-m*b[j],ell));
      images.push(image);
      if(image.every(x=>x===0)){matches++;if(control&&s===ctl[0]&&t===ctl[1]&&e1===2%ell&&e2===3%ell)foundControl=true;}
    }
  }
  if(control&&!foundControl)throw Error('known global unit point failed');
  let one=null;
  if(!matches&&relations.length===1)one=[1];
  if(!matches&&relations.length===2){for(let c=0;c<ell;c++)if(images.every(x=>mod(x[0]+c*x[1],ell)!==0)){one=[1,c];break;}if(!one&&images.every(x=>x[1]!==0))one=[0,1];}
  return {saturated:true,p,ell,primitiveRoot:g,rankRows:choice,unitLogRows:A,relations,one,points,matches,foundControl};
}

const [file,p0,e0]=process.argv.slice(2),p=Number(p0),ell=Number(e0);
if(!file||!e0)throw Error('usage: node single-prime-character.mjs PARI.log p ell');
const lines=readFileSync(file,'utf8').split(/\r?\n/);
const match=lines.find(x=>/^\[\s*"field"/.test(x)).match(/^\[\s*"field"\s*,\s*\[([\d, -]+)\],\s*(-?\d+),\s*(-?\d+),/);
const field={F:match[1].split(',').map(x=>x.trim()),h:match[2],L:match[3]};
const data=lines.filter(x=>/^\[\s*"prime"\s*,/.test(x)).map(s=>JSON.parse(s));
const rows=data.find(x=>x[1]===p)?.[2];
if(!rows||rows.length<2)throw Error('missing independent degree-one places');
console.log(JSON.stringify({target:singlePrime(field,p,rows,ell),positiveControl:singlePrime(field,p,rows,ell,true)},null,2));
