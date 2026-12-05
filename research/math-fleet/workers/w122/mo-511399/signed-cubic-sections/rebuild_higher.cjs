'use strict';
// Reconstruct the rational interpolation in z = D x using monic division.
// Every coefficient is an exact BigInt polynomial in the parameter m.
function iz(a){while(a.length&&a[a.length-1]===0n)a.pop();return a}
function iadd(a,b){let c=Array(Math.max(a.length,b.length));for(let i=0;i<c.length;i++)c[i]=(a[i]||0n)+(b[i]||0n);return iz(c)}
function ineg(a){return a.map(x=>-x)}
function isub(a,b){return iadd(a,ineg(b))}
function imul(a,b){if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)if(a[i])for(let j=0;j<b.length;j++)if(b[j])c[i+j]+=a[i]*b[j];return iz(c)}
function iprod(f){return f.reduce(imul,[1n])}
function idiv(a,b){if(!b.length)throw Error('zero divisor');let c=a.slice();const q=Array(Math.max(0,a.length-b.length+1)).fill(0n);
while(c.length>=b.length){let k=c.length-b.length,d=c.at(-1)/b.at(-1);if(d*b.at(-1)!==c.at(-1))return null;q[k]=d;for(let j=0;j<b.length;j++)c[k+j]-=d*b[j];iz(c)}return c.length?null:iz(q)}
function bigGcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a}
function primitive(a){a=iz(a);if(!a.length)return [];let g=0n;for(let x of a){g=bigGcd(g,x);if(g===1n)break}if(a.at(-1)<0n)g=-g;return g===1n?a:a.map(x=>x/g)}
function pgcd(a,b){a=primitive(a.slice());b=primitive(b.slice());while(b.length){let c=a.slice();while(c.length>=b.length){let j=c.length-b.length,aa=c.at(-1),bb=b.at(-1),d=bigGcd(aa,bb);aa/=d;bb/=d;c=c.map(x=>x*bb);for(let i=0;i<b.length;i++)c[j+i]-=aa*b[i];c=primitive(c)}a=b;b=c}return a}
function xmul(a,b){let r=Array.from({length:a.length+b.length-1},()=>[]);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=iadd(r[i+j],imul(a[i],b[j]));return r}
function xdiv(a,x){let r=Array(a.length-1);r[r.length-1]=a.at(-1);for(let j=r.length-2;j>=0;j--)r[j]=iadd(a[j+1],imul(r[j+1],x));if(iadd(a[0],imul(r[0],x)).length)throw Error("interpolation factor");return r}
function pvec(a){return iz(a.map(x=>BigInt(x)))}
function xchart(f,ix){const aa=f.coefficients.map(pvec),C=pvec(f.coefficient_denominator),D=pvec(f.input_denominator),E=pvec(f.ordinate_denominator);
const ns=ix.map(i=>pvec(f.inputs[i])),ys=ix.map(i=>pvec(f.ordinates[i])),dxs=[];for(let i=0;i<ns.length;i++)for(let j=i+1;j<ns.length;j++)dxs.push(isub(ns[j],ns[i]));
const delta=iprod(dxs),cd=imul(C,D),c3=iprod([cd,cd,cd]),ed=imul(E,delta),scale=imul(ed,ed);
const surf=aa.reduce((acc,a)=>xmul(acc,[cd,a]),[[1n]]).map(co=>imul(co,scale));
const basis=ns.map((xi,i)=>{let den=[1n],basis=[[1n]];for(let j=0;j<ns.length;j++)if(j!==i){den=imul(den,isub(xi,ns[j]));basis=xmul(basis,[ineg(ns[j]),[1n]])}const ratio=idiv(delta,den);if(!ratio)throw Error("Vandermonde");const scale=imul(ys[i],ratio);return basis.map(a=>imul(a,scale))});
return {ns,ys,C,D,E,delta,dxs,c3,surf,basis}}
function buildResidual(chart,z){const {ns,D,E,dxs,c3,surf,basis}=chart;let q=basis[0].map(a=>a.slice());for(let i=1;i<ns.length;i++){let sign=(z>>(ns.length-1-i))&1?-1:1;for(let j=0;j<q.length;j++)q[j]=sign===1?iadd(q[j],basis[i][j]):isub(q[j],basis[i][j])}
let sq=xmul(q,q).map(a=>imul(c3,a));for(let j=0;j<surf.length;j++)sq[j]=isub(sq[j],surf[j]);for(let x of ns)sq=xdiv(sq,x);
let d=[1n];for(let i=0;i<sq.length;i++){sq[i]=imul(sq[i],d);d=imul(d,D)}while(sq.length&&!sq.at(-1).length)sq.pop();
const quick=[[-33n,0n,1n],[5n,1n],...dxs.map(primitive)].filter(g=>g.length>1);
for(let g of quick){while(true){let quot=sq.map(a=>idiv(a,g));if(quot.some(a=>a===null))break;sq=quot}}
let common=sq.filter(z=>z.length).reduce(pgcd);common=primitive(common);if(common.length>1)sq=sq.map(p=>idiv(p,common));let content=0n;for(let p of sq)for(let c of p)content=bigGcd(content,c);if(sq.at(-1).at(-1)<0n)content=-content;return sq.map(p=>p.map(c=>String(c/content)))}
function makeGroup(f,group,from,to){const ix=subsets()[group],ch=xchart(f,ix),out=[];for(let j=from;j<to;j++)out.push(buildResidual(ch,j));return out}
function subsets(){return Array.from({length:7},(_,k)=>Array.from({length:6},(_,i)=>i).filter(i=>i!==5-k));}
const fs=require('node:fs');
const read=f=>fs.readFileSync(__dirname+'/'+f,'utf8');
const family=JSON.parse(read('five-conic-family.json'));
// JSON integer tokens in the symbolic residuals can exceed the binary64 range.
const getRows=name=>JSON.parse(read(name).replace(/-?\d+/g,number=>'"'+number+'"'));
const rows=[...getRows('five-conic-residuals-5.json'),...getRows('five-conic-residuals-6.json')];
let row=0;
for(let k=0;k<7;k++){
 const count=k===6?32:16;
 const computed=makeGroup(family,k,0,count);
 for(let i=0;i<count;i++,row++){
  const H=computed[i],given=rows[row].residual.map(p=>iz(p.map(BigInt)));
  const sign=given.at(-1).at(-1)<0n?-1n:1n;
  if(JSON.stringify(H)!==JSON.stringify(given.map(p=>p.map(x=>String(x*sign)))))throw Error('row '+row);
 }
 console.log('Checked',row,'sign choices');
}
