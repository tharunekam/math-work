"use strict";
function audit(){
 const out={tripleChecks:0,rankChecks:0,fibers:0,labels:0,gaugeChecks:0,extensions:0,parityChecks:0};
 let seed=0x17cafeb1;function rnd(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0}
 function chk(x,msg){if(!x)throw Error(msg)}
 function parity(x){let p=0;while(x){p^=1;x&=x-1}return p}
 function sym(a,b,h){const k=h/2, mask=(1<<k)-1;return parity(((a&mask)&(b>>k))^((b&mask)&(a>>k)))}
 function rank(rows){const piv=new Map();for(let x of rows){while(x){let k=31-Math.clz32(x);if(piv.has(k))x^=piv.get(k);else{piv.set(k,x);break}}}return piv.size}
 for(const h of [2,4,6]){
  const n=1<<h;let orth=0;
  for(let a=0;a<n;a++)for(let b=0;b<n;b++)for(let c=0;c<n;c++){
   const k=rank([a|(c<<(2*h)),(b<<h)|(c<<(2*h))]);
   chk(k===Math.min(2,Number(a!==0)+Number(b!==0)+Number(c!==0)),"coefficient rank");out.rankChecks++;
   if(!sym(a,b,h)&&!sym(a,c,h)&&!sym(b,c,h))orth++;
   out.tripleChecks++;
  }
  const expected=n+(n-1)*(n/2)+(n-1)*(n+(n/2-2)*(n/4));chk(orth===expected,"orthogonal triple count");
  for(let t=0;t<500;t++){
   const L=1+rnd()%12;
   const labels=Array.from({length:L},()=>rnd()%n);
   const z0=rnd()%n,rhs=labels.map(w=>sym(z0,w,h));
   const r=rank(labels);let c=0;
   for(let z=0;z<n;z++){if(labels.every((w,i)=>sym(z,w,h)===rhs[i]))c++;out.labels++}
   chk(c===(1<<(h-r)),"fiber rank count");out.fibers++;
  }
 }
 for(let trial=0;trial<120;trial++){
  const m=4+rnd()%5,h=2+2*(rnd()%3),n=1<<m;
  const mat=Array.from({length:m},()=>Array(m).fill(0));
  for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)mat[i][j]=rnd()%(1<<h);
  function F(x,y){let z=0;for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){
   const a=(x>>i&1)*(y>>j&1),b=(x>>j&1)*(y>>i&1);if(a^b)z^=mat[i][j];
  }return z}
  const B=(a,b,c,d)=>sym(F(a,b),F(c,d),h);
  const omega=(a,b,c,d)=>B(a,b,c,d)^B(a,c,b,d)^B(a,d,b,c);
  const C=(a,b,c,d)=>B(a,b,c,d)^omega(a,b,c,d);
  const T=(s,u,v,x)=>B(x,v,s,u)^B(u,v,s,x);
  for(let i=0;i<200;i++){
   const [s,u,v,x,y]=Array.from({length:5},()=>rnd()%n);
   chk(C(s,v,u,x)===T(s,u,v,x),"gauge");
   chk(C(s,v,u,x)===C(u,x,s,v),"exchange");
   chk(C(s,v,u,x)===(C(s^y,v,u,x)^C(y,v,u,x)),"linear");
   chk(omega(s,u,v,x)===omega(v,u,s,x),"symmetry");
   chk(omega(s,u,s,x)===0&&C(s,u,s,u)===0&&C(s,s,v,x)===0,"alternation");
   chk(T(s,u,x,v)===(B(s,u,v,x)^B(s,v,u,x)),"block");
   out.gaugeChecks+=6;
  }
  const H=[];
  function good(v){
   for(let i=0;i<H.length;i++)for(let j=0;j<H.length;j++)for(let k=j+1;k<H.length;k++)if(C(v,H[i],H[j],H[k]))return false;
   for(let i=0;i<H.length;i++)for(let j=i+1;j<H.length;j++)if(C(v,H[i],v,H[j]))return false;
   return true;
  }
  for(let step=0;step<m;step++){
   let whole=[0],D=[0];const d=H.length;
   for(const e of H)whole=whole.concat(whole.map(x=>x^e));
   for(let i=0;i<m;i++){const e=1<<i;if(!whole.includes(e)){whole=whole.concat(whole.map(x=>x^e));D=D.concat(D.map(x=>x^e))}}
   chk(D.length===(1<<(m-d)),"complement");
   const zeros=D.filter(good);
   if(m-d>(d+2)*d*(d-1)/2){chk(zeros.length%2===0&&zeros.length>=2,"parity");out.parityChecks++}
   if(zeros.length<2)break;
   H.push(zeros.find(x=>x!==0));
   for(let i=0;i<H.length;i++)for(let j=i+1;j<H.length;j++)for(let k=0;k<H.length;k++)for(let l=k+1;l<H.length;l++)chk(C(H[i],H[j],H[k],H[l])===0,"extension");
   out.extensions++;
  }
 }
 return out;
}
console.log(JSON.stringify(audit(),null,2));
