'use strict';

function jacobianWords(row, radius, basis) {
  const {m,T,g,A,E,j}=Object.fromEntries(Object.entries(row).map(([k,v])=>[k,BigInt(v)]));
  const a=g*A,b=g*E,N=1n+2n*m*E,s=j<0n?-1n:1n;
  let P=1n,Q=1n;
  for(let i=0n;i<s*j;i++)[P,Q]=[N*P+s*a*Q,s*b*P+N*Q];
  const P1=N*P+a*Q,Q1=b*P+N*Q,u=(P*P-1n)/a,v=(P1*P1-1n)/a,w=N*u+P*Q;
  const C=(a+b+2n*(N+1n)*w)/g,reg=g*w/(m*E),D=A*E*C,B=A*E+A*C+E*C,F=A+E+C;
  const raw=[[0n,1n],[m,T*((N+1n)*P+a*Q)/2n],[g*u,P*Q*(u+w)],[g*v,P1*Q1*(v+w)],[reg,1n+C*reg]];
  const h=BigInt(Math.round(Math.sqrt(Number(m))));
  if(h*h!==m)throw Error("square height expected");
  const scale = basis==="half" ? h : basis==="small" ? m*g : 1n;
  const coeff=scale**4n*27n*(3n*D*F-B*B), constant=scale**6n*27n*(2n*B**3n-9n*B*D*F+27n*D*D);
  const points=raw.map(([x,y])=>[scale**2n*(9n*D*x+3n*B),scale**3n*27n*D*y]);
  if(basis==="small"){
    const chord=v+(1n-N)*w-N*u;
    const qx=scale**2n*(9n*A+3n*m*B)/m;
    const qy=-27n*scale**2n*(scale*D+A*chord);
    points.push([qx,qy]);
  }
  if(basis==="half"){
    function root(z){
      let a=1n<<BigInt(Math.ceil(z.toString(2).length/2));
      for(;;){const b=(a+z/a)/2n;if(b>=a){if(a*a!==z)throw Error("non-square Kummer coordinate");return a}a=b}
    }
    let ra=root(A+m*E*C),re=root(A*(1n+m*C)),rc=root(A*(1n+m*E));
    const chord=v+(1n-N)*w-N*u;
    const yNumerator=-(h**3n)*D*g-h*A*chord;
    if(yNumerator%g)throw Error("nonintegral scaled point");
    const ys=yNumerator/g;
    if(ra*re*rc!==-ys)ra=-ra;
    if(ra*re*rc!==-ys)throw Error("incorrect sign of Kummer radicals");
    const pair=ra*re+ra*rc+re*rc;
    const qx=9n*(A+pair)+3n*m*B;
    const qy=27n*(ra*re*rc-(ra+re+rc)*pair);
    const sx=9n*A+3n*m*B, sy=27n*ys;
    const l=3n*qx*qx+coeff, den=2n*qy;
    if(l*l!==den*den*(sx+2n*qx)||l*(qx-sx)!==den*(sy+qy))throw Error("halving failed");
    points.push([qx,qy]);
  }
  for(const [x,y] of points)if(y*y!==x*x*x+coeff*x+constant)throw Error("short curve transformation");
  const chosen = (basis === "small" || basis === "half") ? points[5] : basis === "next" ? points[3] : points[2];
  points.splice(2,points.length-2,chosen);
  const seen=new Set(raw.map(([x])=>x)),hits=[];let words=0,tests=0,infinities=0;
  function add(J, point, sign) {
    const [x,y0]=point,y=sign*y0;
    if(!J)return[x,y,1n];
    const [X,Y,Z]=J,Z2=Z*Z,H=x*Z2-X,R=y*Z*Z2-Y;
    if(H===0n){
      if(R!==0n||Y===0n)return null;
      const yy=Y*Y,S=4n*X*yy,M=3n*X*X+coeff*Z2*Z2,X3=M*M-2n*S;
      return[X3,M*(S-X3)-8n*yy*yy,2n*Y*Z];
    }
    const HH=H*H,HHH=HH*H,V=X*HH,X3=R*R-HHH-2n*V;
    return[X3,R*(V-X3)-Y*HHH,Z*H];
  }
  const pointsByKey=new Map();
  function gcd(a,b){if(a<0n)a=-a;while(b){const r=a%b;a=b;b=r}return a}
  function record(n,d,word,translate){
    if(d===0n)return;if(d<0n){n=-n;d=-d}
    if(n*A*C<=(C-2n*A)*d)return;
    n*=D;
    const p=C*(E-A),q=E*(C-A);
    const limit=(p*(n+E*C*d)-1n)/(d*q*(q-p));
    if(limit<1n)return;
    let rem=n%d,den=d,prev=0n,curr=1n;
    while(rem){const next=(den/rem)*curr+prev;if(next>limit)return;
      const r=den%rem;den=rem;rem=r;prev=curr;curr=next;}
    n=n*curr/d;d=curr;
    const key=n+'/'+d;
    if(!pointsByKey.has(key))pointsByKey.set(key,{n,d});
  }
  function visit(J,word,last,priorSign) {
    if(word.length){
      words++;
      if(J){
        const Z2=J[2]*J[2],n=J[0]-3n*B*scale**2n*Z2,d=9n*D*scale**2n*Z2;
        record(n,d,word,0);
        for(const [U,V,W,label] of [[A,E,C,1],[E,A,C,2],[C,A,E,3]])
          record((U-V-W)*d-V*W*n,V*W*(d+U*n),word,label);
      }else infinities++;
    }
    if(word.length===radius)return;
    for(let i=last;i<points.length;i++){
      const signs=word.length===0?[1n]:i===last?[priorSign]:[1n,-1n];
      for(const s of signs)visit(add(J,points[i],s),[...word,Number(s)*(i+1)],i,s);
    }
  }
  visit(null,[],0,1n);
  for(const [x] of raw)record(x,1n,[],0);
  const roots=[-E*C,-A*C,-A*E],pts=[...pointsByKey.values()];
  const gaps=roots.slice(0,2).map(e=>roots[2]-e),nums=pts.map(q=>roots.slice(0,2).map(e=>q.n-e*q.d));
  const adj=pts.map(()=>new Set());let edges=0;
  for(let i=0;i<pts.length;i++)for(let j=0;j<i;j++){
    const x=pts[i],y=pts[j],dmax=x.d>y.d?x.d:y.d;
    if(gaps.some((g,k)=>nums[i][k]<=g*dmax||nums[j][k]<=g*dmax))continue;
    const den=x.d/gcd(x.d,y.d)*y.d;
    if(gaps.some((g,k)=>nums[i][k]<=g*den||nums[j][k]<=g*den||gcd(nums[i][k],nums[j][k])<=g*den))continue;
    adj[i].add(j);adj[j].add(i);edges++;
  }
  let max=0;const big=[];
  function extend(used,nodes){
    if(used.length>max)max=used.length;
    if(used.length>=5)big.push(used.map(i=>[String(pts[i].n),String(pts[i].d)]));
    for(let i=0;i<nodes.length;i++){
      if(used.length+nodes.length-i<Math.min(5,max+1))break;
      const v=nodes[i];extend([...used,v],nodes.slice(i+1).filter(u=>adj[v].has(u)));
    }
  }
  extend([],Array.from(adj,(_,i)=>i).sort((a,b)=>adj[b].size-adj[a].size));
  if(max<4)throw Error("failed to recover original four marks");
  return{row,radius,points:pts.length,necessary_edges:edges,max_clique:max,large:big};
}

const models = require('./resonant-square-height.json').models;
const results = models.map(({parameters})=>jacobianWords(parameters,6,'half'));
console.log(JSON.stringify({count:results.length,radius:6,eligible:results.reduce((s,r)=>s+r.points,0),edges:results.reduce((s,r)=>s+r.necessary_edges,0),maximum:Math.max(...results.map(r=>r.max_clique)),models:results},null,2));
