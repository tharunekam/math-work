function rationalArithmetic(){
 const Z=x=>BigInt(x),abs=x=>x<0n?-x:x,gc=(a,b)=>{a=abs(a);b=abs(b);while(b){let c=a%b;a=b;b=c}return a};
 const tr=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a};
 const add=(a,b)=>tr(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
 const sc=(a,k)=>k===0n?[]:a.map(x=>x*k),sub=(a,b)=>add(a,sc(b,-1n));
 const mp=(a,b)=>{if(!a.length||!b.length)return[];let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
 const content=a=>a.reduce(gc,0n),primitive=a=>{let c=content(a);if(!c)return[];if(a.at(-1)<0n)c=-c;return a.map(z=>z/c)};
 const remainder=(a,b)=>{while(a.length>=b.length){let x=a.at(-1),y=b.at(-1),g=gc(x,y),k=a.length-b.length;a=primitive(sub(sc(a,y/g),[...Array(k).fill(0n),...sc(b,x/g)]))}return a};
 const gcd=(a,b)=>{a=primitive(a);b=primitive(b);while(b.length){let c=remainder(a,b);a=b;b=c}return a};
 function divpoly(a,b){if(!b.length)throw Error('zero polynomial divisor');let q=Array(Math.max(0,a.length-b.length+1)).fill(0n);a=a.slice();while(a.length>=b.length){let k=a.length-b.length;let c=a.at(-1)/b.at(-1);if(c*b.at(-1)!==a.at(-1))throw Error('nonintegral polygon quotient');q[k]=c;for(let i=0;i<b.length;i++)a[k+i]-=c*b[i];tr(a)}if(a.length)throw Error('nonexact division');return q}
 const dp=a=>a.slice(1).map((c,i)=>BigInt(i+1)*c);
 function normal(a,b=[1n]){a=tr(a);b=tr(b);if(!b.length)throw Error('rational pole in normalization');if(!a.length)return [[],[1n]];let g=gcd(a,b);if(g.length>1){a=divpoly(a,g);b=divpoly(b,g)}let c=gc(content(a),content(b));if(b.at(-1)<0n)c=-c;return [a.map(z=>z/c),b.map(z=>z/c)]}
 const poly=a=>normal(a.map(Z)),n=k=>poly([k]),v=poly([0,1]),plus=(a,b)=>normal(add(mp(a[0],b[1]),mp(b[0],a[1])),mp(a[1],b[1])),neg=a=>[sc(a[0],-1n),a[1]],minus=(a,b)=>plus(a,neg(b)),times=(a,b)=>normal(mp(a[0],b[0]),mp(a[1],b[1])),over=(a,b)=>normal(mp(a[0],b[1]),mp(a[1],b[0])),der=a=>normal(sub(mp(dp(a[0]),a[1]),mp(a[0],dp(a[1]))),mp(a[1],a[1])),pow=(a,k)=>{if(k<0)return pow(over(n(1),a),-k);let r=n(1);while(k){if(k%2)r=times(r,a);k=Math.floor(k/2);if(k)a=times(a,a)}return r};
 return {gc,tr,add,sc,sub,mp,content,primitive,remainder,gcd,divpoly,dp,normal,poly,n,v,plus,neg,minus,times,over,der,pow}
}

function characterData(){
 const {n,poly,v,plus,minus,times,over,der,pow}=rationalArithmetic(),prod=(...x)=>x.reduce(times,n(1)),sum=(...x)=>x.reduce(plus,n(0));
 const D=poly([8,10,-1]),N=poly([-8,-6,1]),F=poly([64,0,76,0,1]),G=poly([-40,-2,5]),GF=times(F,G);
 const P=prod(n(6),D,poly([-4,1]),poly([2,1]),F),Q=prod(n(4),D,v,pow(G,2)),lambda=over(P,Q),dl=der(lambda),dl2=der(dl),diff=x=>over(der(x),dl);
 const inputs=[[n(0),pow(D,3)],[poly([-56,2,1]),poly([18432,-7680,4224,-288,-336,48])],[sum(times(n(4),N),D),prod(n(4),sum(times(n(2),N),D),sum(times(n(3),N),D),sum(times(n(4),N),times(n(3),D)))]];
 const L0=prod(n(4),lambda,minus(n(1),lambda)),L1=prod(n(4),minus(n(1),times(n(2),lambda)));
 const chars=inputs.map(([x0,y0])=>{let X=prod(GF,plus(D,x0)),Y=prod(GF,y0),xi=over(X,Q),u=diff(xi),uu=diff(u),rm=minus(xi,lambda);
  return plus(over(times(n(2),Y),prod(pow(Q,2),pow(rm,2))),prod(over(Q,Y),plus(prod(L0,sum(over(u,times(n(2),rm)),uu,prod(n(-1),u,minus(over(diff(Y),Y),prod(over(n(3),n(2)),over(diff(Q),Q)))))),times(L1,u))))});
 const W=sum(...[0,1,2].flatMap(i=>[1,2].map(shift=>{let j=(i+shift)%3,k=3-i-j;return prod(n(shift===1?1:-1),chars[i],der(chars[j]),der(der(chars[k])))})));
 const A=over(L0,pow(dl,2)),B=minus(over(L1,dl),over(times(L0,dl2),pow(dl,3)));
 return {P,Q,lambda,characters:chars,W,A,B};
}

function contactTable(data){
 const {gc,tr,add,sc,sub,mp,content,primitive,remainder,gcd,divpoly,dp,normal,poly,n,v,plus,neg,minus,times,over,der,pow}=rationalArithmetic();
 const parse=f=>f.map(a=>a.map(BigInt));let P=parse(data.P),Q=parse(data.Q),gap=minus(Q,P),W=parse(data.W),A=parse(data.A),B=parse(data.B),chars=data.characters.map(parse);
 const all=[P,Q,gap,W,A,B,...chars];let atoms=[];
 function insert(f){f=primitive(f);if(f.length<2)return;let out=[];for(const a of atoms){let g=gcd(a,f);if(g.length>1){out.push(g);let q=divpoly(a,g);if(q.length>1)out.push(q);f=divpoly(f,g)}else out.push(a)}if(f.length>1)out.push(f);atoms=out}
 for(let f of all)for(let u of f){let a=primitive(u);while(a.length>1){let d=gcd(a,dp(a)),s=divpoly(a,d);insert(s);a=d}}
 function val(f,a){if(!a)return f[1].length-f[0].length;function order(h){if(!h.length)throw Error('zero polynomial');let x=0;while(h.length>=a.length&&remainder(h,a).length===0){h=divpoly(h,a);x++}return x}return order(f[0])-order(f[1]);}
 function local(a,generic=false){const ord=f=>generic?0:val(f,a);const m=Math.min(0,ord(P),ord(Q));let av=ord(A),bv=ord(B),wv=ord(W);
   if(!a&&!generic){av+=4;bv=val(minus(over(times(n(2),A),pow(v,3)),over(B,pow(v,2))),null);wv-=6}
   const N=Math.min(...chars.map(ord)),U=wv-2*N+2,loss=Math.max(0,2-av,1-bv),K=Math.max(0,U+m/2+loss);let rootMax=Math.max(ord(P)+ord(Q),ord(P)+ord(gap),ord(Q)+ord(gap));return {factor:a?a.map(String):generic?'generic':'infinity',ordA:av,ordB:bv,ordW:wv,N,m,K,defect:rootMax-2*m+4*K};}
 return [...atoms.map(a=>local(a)),local(null),local(null,true)];
}

function extraInputs(){
 const {n,poly,v,plus,minus,times,over,der,pow}=rationalArithmetic(),prod=(...x)=>x.reduce(times,n(1)),sum=(...x)=>x.reduce(plus,n(0)),D=poly([8,10,-1]),N=poly([-8,-6,1]),F=poly([64,0,76,0,1]),G=poly([-40,-2,5]),GF=times(F,G),P=prod(n(6),D,poly([-4,1]),poly([2,1]),F),Q=prod(n(4),D,v,pow(G,2));
 const inputs=[[n(0),pow(D,3)],[poly([-56,2,1]),poly([18432,-7680,4224,-288,-336,48])],[sum(times(n(4),N),D),prod(n(4),sum(times(n(2),N),D),sum(times(n(3),N),D),sum(times(n(4),N),times(n(3),D)))]];
 const gs=inputs.map(([x,y])=>[times(GF,plus(D,x)),times(GF,y)]);
 const add=([x,y],[u,w])=>{const m=over(minus(w,y),minus(u,x)),X=sum(pow(m,2),P,Q,times(n(-1),x),times(n(-1),u));return [X,minus(times(m,minus(x,X)),y)]};
 const T=[Q,n(0)],src=gs[0][0];const selected=[add(gs[2],T),add(gs[1],T),add(add(gs[0],gs[1]),gs[2])];const result=selected.map(([X])=>minus(over(X,src),n(1)));
 const denom=[poly([-8,6,1]),poly([4,-1,1]),poly([16,2,1])];for(let i=0;i<3;i++){let h=plus(result[i],over(pow(D,2),times(n(i===1?4:1),pow(denom[i],2))));if(h[0].length)throw Error('identity '+i)}
 return result.map(f=>f.map(a=>a.map(String)))}

export {characterData,contactTable,extraInputs};

