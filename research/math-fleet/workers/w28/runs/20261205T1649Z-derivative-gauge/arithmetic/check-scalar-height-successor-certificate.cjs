"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const c=JSON.parse(fs.readFileSync(process.argv[2]||"scalar-height-successor-certificate.json","utf8"));
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){const t=a%b;a=b;b=t;}return a;}
class R{
 constructor(n,d=1){n=BigInt(n);d=BigInt(d);assert(d!==0n);if(d<0n){d=-d;n=-n;}const g=gcd(n,d);this.n=n/g;this.d=d/g;}
 add(x){x=r(x);return r(this.n*x.d+x.n*this.d,this.d*x.d);}
 sub(x){x=r(x);return r(this.n*x.d-x.n*this.d,this.d*x.d);}
 mul(x){x=r(x);return r(this.n*x.n,this.d*x.d);}
 div(x){x=r(x);return r(this.n*x.d,this.d*x.n);}
 cmp(x){x=r(x);const e=this.n*x.d-this.d*x.n;return e<0n?-1:e>0n?1:0;}
 repr(){return this.n+"/"+this.d;}
}
function r(n,d){return n instanceof R?n:new R(n,d);}
const expected=[[7,10,216545,216555],[30,43,217590,217600]],report=[];
const D=c.grid.step_denominator,cap=c.grid.last;assert.equal(D,100);assert.equal(cap,8);assert.equal(c.grid.first,1);
assert.equal(c.grid.ordinate_scale,1e9);assert.equal(c.variants.length,expected.length);
for(let j=0;j<expected.length;j++)for(const mode of ["upper","lower"]){
 const data=c.variants[j],a=r(...data.cut),b=data[mode],upper=mode==="upper",rho=r(...b.rho),lam=r(...b.lambda),v=b.ordinates.map(t=>r(t));
 assert.equal(v.length,701);assert(a.cmp(r(expected[j][0],expected[j][1]))===0);assert(rho.cmp(r(expected[j][upper?2:3],100000))===0);
 assert(lam.cmp(r(upper?999995:1000005,1000000))===0);
 for(const q of v)assert(q.cmp(0)>0);
 const n=v.length-1,S=[r(0)],tail=v[n].sub(v[n-1]).mul(D),step=r(1,D);
 if(upper)assert(tail.cmp(0)>0);
 for(let i=0;i<n;i++)S.push(S[i].add(v[i].add(v[i+1]).mul(step).div(2)));
 function place(x){const u=x.sub(1).mul(D),i=Number(u.n/u.d);return [i,u.sub(i)];}
 function f(x){if(x.cmp(cap)>=0)return upper?v[n].add(tail.mul(x.sub(cap))):x.cmp(cap)===0?v[n]:r(0);
  const [i,u]=place(x);return v[i].add(v[i+1].sub(v[i]).mul(u));}
 function primitive(x){if(x.cmp(1)<=0)return r(0);if(x.cmp(cap)>=0){const u=x.sub(cap);return upper?S[n].add(u.mul(v[n])).add(u.mul(u).mul(tail).div(2)):S[n];}
  const [i,u]=place(x);return S[i].add(step.mul(u.mul(v[i]).add(v[i+1].sub(v[i]).mul(u).mul(u).div(2))));}
 function gap(x){const T=x.add(1),g=lam.mul(T).mul(f(x)).sub(primitive(T)).sub(rho.sub(1).mul(primitive(a.mul(T))));return upper?g:r(0).sub(g);}
 const end=r(upper?12:cap),points=new Map();
 function add(x){if(x.cmp(1)>=0&&x.cmp(end)<=0)points.set(x.repr(),x);}
 add(r(1));add(end);
 for(let i=0;i<=n;i++){const knot=r(1).add(r(i,D));add(knot);add(knot.sub(1));add(knot.div(a).sub(1));}
 const x=[...points.values()].sort((l,t)=>l.cmp(t));let smallest,controls=0;
 function verify(q){assert(q.cmp(0)>0);controls++;if(!smallest||q.cmp(smallest)<0)smallest=q;}
 for(let i=1;i<x.length;i++){const l=x[i-1],t=x[i],L=gap(l),T=gap(t),middle=gap(l.add(t).div(2)).mul(2).sub(L.add(T).div(2));verify(L);verify(middle);verify(T);}
 if(upper){const g=gap(end),g1=gap(end.add(1)),g2=gap(end.add(2)),second=g2.sub(g1.mul(2)).add(g);verify(g);verify(second);verify(g1.sub(g).sub(second.div(2)));}
 report.push({short_u:a.repr(),mode,rho:rho.repr(),lambda:lam.repr(),quadratic_intervals:x.length-1,positive_controls:controls,smallest_control:smallest.repr()});
}
const fixedU=[];
for(const [aa,bb,low,high] of [[7,10,2123377,2123378],[30,43,2133561,2133562]]){
 const a=r(aa,bb),c=r(1,4);
 function num(rho,slack){const q=rho.sub(1),A=r(1).sub(q.mul(a).mul(a)).div(2),B=r(1).add(q.mul(c).mul(a)),C=rho.mul(c.add(r(1,2)));return A.sub(slack).mul(C).mul(4).sub(B.sub(r(3,4).mul(slack)).mul(B.sub(r(3,4).mul(slack))));}
 assert(num(r(low,1000000),r(0)).cmp(0)>0&&num(r(high,1000000),r(0)).cmp(0)<0);
 const entry={cut:a.repr(),fixed_U_threshold_bracket:[r(low,1000000).repr(),r(high,1000000).repr()]};
 if(aa===7){const positive=num(r(212,100),r(1,2000));assert(positive.cmp(0)>0);entry.original_2_12_discriminant_margin=positive.repr();}
 fixedU.push(entry);
}
console.log(JSON.stringify({piecewise_checks:report,fixed_U_checks:fixedU},null,2));
