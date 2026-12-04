function harmonic(n=30) {
  const abs=x=>x<0n?-x:x;
  const gcd=(a,b)=>{for(a=abs(a),b=abs(b);b;)[a,b]=[b,a%b];return a};
  const lcm=(a,b)=>a/gcd(a,b)*b;
  const Q=(a,b=1n)=>{if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b};const g=gcd(a,b);return [a/g,b/g]};
  const plus=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const minus=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
  const times=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
  const divide=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);const sq=a=>times(a,a);
  const cmp=(a,b)=>{const c=minus(a,b)[0];return c<0n?-1:c>0n?1:0};
  const digs=a=>a[0]+"/"+a[1];
  const P=[Q(12n),Q(36n)],z=Q(0n),r=Q(6n),span=Q(12n);
  const add=(a,b)=>{if(!a||!b)return a??b;if(cmp(a[0],b[0])===0&&cmp(plus(a[1],b[1]),z)===0)return null;
    const m=cmp(a[0],b[0])===0?divide(minus(times(Q(3n),sq(a[0])),Q(36n)),times(Q(2n),a[1])):divide(minus(a[1],b[1]),minus(a[0],b[0]));
    const x=minus(minus(sq(m),a[0]),b[0]);return [x,minus(times(m,minus(a[0],x)),a[1])]};
  const roots=[-6n,0n,6n],mpts=[];let t=null;
  for(let j=1;j<=n;j++){t=add(t,P);const dbl=add(t,t);if(!dbl)throw Error("unexpected torsion");
   const sr=roots.map(e=>{const rest=roots.filter(f=>f!==e);return divide(minus(sq(minus(t[0],Q(e))),Q((e-rest[0])*(e-rest[1]))),times(Q(2n),t[1]))});
   if(sr.some((u,i)=>cmp(sq(u),minus(dbl[0],Q(roots[i])))!==0))throw Error("duplication");
   const rows=[dbl[0],...roots.map(e=>add(dbl,[Q(e),z])[0])];mpts.push({j,rows,roots:sr});}
  function greatestGCD(a,b){const d=lcm(a[1],b[1]);return Q(gcd(a[0]*(d/a[1]),b[0]*(d/b[1])),d)}
  const cdata=[];
  for(let c=0;c<4;c++){
   const x=mpts.map(p=>p.rows[c]),n=x.length;const output={branch:["infinity","-6","0","6"][c],eligibleRows:x.filter(s=>cmp(s,r)>0).length,triples:0,passed:0,maxSize:0,examples:[]};
   if(output.eligibleRows===0){if(x.some(s=>cmp(s,Q(-6n))<0))throw Error("opposite orientation");cdata.push(output);continue}
   const xs=x.map((v,i)=>({v,i})).filter(p=>cmp(p.v,r)>0);
   function descend(taken,start,h){output.maxSize=Math.max(output.maxSize,taken.length);if(taken.length>=3&&output.examples.length<8)output.examples.push({indices:taken.map(p=>p.i+1),h:digs(h)});
    for(let j=start;j<xs.length;j++){const q=xs[j],d=minus(q.v,taken[0].v);const h2=greatestGCD(h,d);if(taken.length===2)output.triples++;if(cmp(h2,span)<=0)continue;if(taken.length===2)output.passed++;descend([...taken,q],j+1,h2)}}
   for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++){let d=minus(xs[j].v,xs[i].v);if(d[0]<0n)d=Q(-d[0],d[1]);if(cmp(d,span)>0)descend([xs[i],xs[j]],j+1,d);}
   cdata.push(output);}
  function rootCheck(x){if(x<0n)return false;if(x<2n)return true;let k=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){const y=(k+x/k)/2n;if(y>=k)return k*k===x;k=y;}}
  const individual=[];
  for(let c=0;c<4;c++)for(const p of mpts){const X=p.rows[c],D=X[1],N=X[0];if(N<=6n*D+12n*D*D)continue;
    const candidates=[];for(let v=D;12n*v*D<N-6n*D;v+=D){const W=N*(v/D);for(let u=6n*v+1n;u<W;u++){if(gcd(u,v)!==1n)continue;
      if(u*(u+6n*v)>6n*(W-u))break;const L=lcm(u,lcm(u+6n*v,u-6n*v));if((W-u)%L||!rootCheck(u*(u-6n*v)*(u+6n*v)*v))continue;
      const co=[L/(u+6n*v),L/u,L/(u-6n*v)], x=(W-u)/L, F=co.reduce((s,a)=>s*(1n+a*x),1n);
      if(!rootCheck(F))throw Error("candidate ordinates");candidates.push({origin:u+"/"+v,abcs:co.map(String),x:x.toString()});}}
    individual.push({chart:["infinity","-6","0","6"][c],j:p.j,X:digs(X),candidates});}
  const first=mpts.slice(0,6),common=first.flatMap(p=>p.roots).reduce((l,s)=>lcm(l,s[1]),1n);
  return {ellipticCurve:"Y²=X³−36X",basePoint:["12","36"],n,individual,firstSix:{scaleRoot:common.toString(),marks:first.map(p=>digs(p.rows[0])),sqrtOfEachTranslation:first.map(p=>p.roots.map(digs))},charts:cdata}
}
module.exports=harmonic;
