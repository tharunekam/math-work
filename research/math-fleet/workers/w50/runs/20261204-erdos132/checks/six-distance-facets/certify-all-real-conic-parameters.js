'use strict';
function cover(F,old){
 const S=BigInt(old.rootScale),parts=[],trim=x=>{while(x.length&&!x.at(-1))x.pop();return x},zero=[],one=[1n];
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
 const sc=(a,k)=>trim(a.map(x=>x*k)),mul=(a,b)=>{if(!a.length||!b.length)return [];const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)};
 const abs=x=>x<0n?-x:x,ig=(a,b)=>b?ig(b,a%b):abs(a);
 const prim=a=>{const d=a.reduce(ig,0n)*(a.at(-1)<0n?-1n:1n);return a.length?a.map(x=>x/d):[]};
 const gcd=(a,b)=>{a=prim(a);b=prim(b);while(b.length){while(a.length>=b.length){const h=a.length-b.length,c=a.at(-1);a=prim(add(sc(a,b.at(-1)),[...Array(h).fill(0n),...sc(b,-c)]));}[a,b]=[b,a];}return a};
 function div(a,b){if(!b.length)throw Error('zero divisor');let q=[];while(a.length>=b.length){const h=a.length-b.length,c=a.at(-1)/b.at(-1);if(c*b.at(-1)!==a.at(-1))throw Error('not integral');q=add(q,[...Array(h).fill(0n),c]);a=add(a,[...Array(h).fill(0n),...sc(b,-c)]);}if(a.length)throw Error('not divisible');return prim(q);}
 for(const raw of F.exceptional){let a=prim(raw.map(BigInt));for(let i=0;i<parts.length&&a.length>1;i++){const b=parts[i],d=gcd(a,b);if(d.length<=1)continue;a=div(a,d);if(b.join()!==d.join()){parts[i]=d;parts.push(div(b,d));}}if(a.length>1)parts.push(a);}
 if(parts.length!==old.coprimeParameterFactors)throw Error('exceptional factor count changed');
 function hom(p,n,d){let acc=[],D=[1n];for(let i=p.length-1;i>=0;i--){D=mul(D,d);acc=add(sc(D,p[i]),mul(n,acc))}return acc;}
 const sign=p=>p.length&&p[0]>0n&&p.every(x=>x>=0n)?1:p.length&&p[0]<0n&&p.every(x=>x<=0n)?-1:0;
 return parts.map(p=>{
  const known=old.roots.filter(r=>p.join()===r.factor.join()).map(r=>{const [l,h]=r.t.map(BigInt);return {lo:l===h?l-1n:l,hi:l===h?h+1n:h,root:r.root}});
  const B=(3n+p.reduce((a,q)=>abs(q)>a?abs(q):a,0n)/abs(p.at(-1)))*S,start=-B,end=B;
  const lower=sign(hom(p,[start,-1n],[S])),upper=sign(hom(p,[end,1n],[S]));if(!lower||!upper)throw Error('unsigned unbounded region');
  const cells=[];function gap(l,h,depth=0){if(l===h)return;if(l>h||depth>80)throw Error('bad gap subdivision');const signum=sign(hom(p,[l,h],[S,S]));if(signum){cells.push({lo:String(l),hi:String(h),root:-1,sign:signum});return;}const m=(l+h)>>1n;if(m===l||m===h)throw Error('cannot prove dyadic gap');gap(l,m,depth+1);gap(m,h,depth+1);}
  let pos=start;for(const r of known){gap(pos,r.lo);cells.push({lo:String(r.lo),hi:String(r.hi),root:r.root,sign:0});pos=r.hi;}gap(pos,end);
  return {factor:p.map(String),den:String(S),start:String(start),end:String(end),lower,upper,cells};
 });
}
module.exports=cover;
if(require.main===module){
 const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8')),
  F=read('seven-five-generic-conic-closure.json'),special=read('seven-five-special-conic-closure.json');
 const full=F.map((f,i)=>({idx:f.idx,rows:cover(f,special[i])}));const stats=full.map(r=>({idx:r.idx,factors:r.rows.length,bays:r.rows.flatMap(z=>z.cells).filter(q=>q.root>=0).length,gaps:r.rows.flatMap(z=>z.cells).filter(q=>q.root<0).length,tails:2*r.rows.length}));
 console.log(JSON.stringify(process.argv.includes('--full')?full:stats));
}

