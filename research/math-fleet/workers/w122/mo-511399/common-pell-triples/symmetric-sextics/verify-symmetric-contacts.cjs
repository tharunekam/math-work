const fs=require('node:fs');const path=require('node:path');
const Z=BigInt,abs=x=>x<0n?-x:x;
function gcd(x,y){x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x}
function lcm(x,y){return x/gcd(x,y)*y}
function R(x,y=1n){if(!y)throw Error('infinity');if(y<0n){x=-x;y=-y}let d=gcd(x,y);return [x/d,y/d]}
function add(a,b){return R(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}function mul(a,b){return R(a[0]*b[0],a[1]*b[1])}function sub(a,b){return R(a[0]*b[1]-a[1]*b[0],a[1]*b[1])}function div(a,b){return R(a[0]*b[1],a[1]*b[0])}function neg(a){return [-a[0],a[1]]}function cmp(a,b){let t=a[0]*b[1]-a[1]*b[0];return t<0n?-1:t>0n?1:0}function sq(a){return [a[0]*a[0],a[1]*a[1]]}
const zero=R(0n),one=R(1n);function root(n){if(n<2n)return n;let x=1n<<Z((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}

function quotientDescent(limit,lowMax=1,highMax=limit){
 function gcd(a,b){while(b)[a,b]=[b,a%b];return Math.abs(a);}
 function sfds(n){const f=[];for(let p=2;p*p<=n;p++){if(n%p===0){f.push(p);while(n%p===0)n/=p;}}if(n>1)f.push(n);return f;}
 function divisors(ps){let v=[1];for(const p of ps)v=v.concat(v.map(z=>z*p));return v;}
 const pc=[];for(let p=3;p<=197;p+=2)if(sfds(p).length===1&&sfds(p)[0]===p)pc.push(p);
 const qcache=new Map;function table(m,p){if(qcache.has(m))return qcache.get(m);const squares=new Uint8Array(m),pairs=[];for(let i=0;i<m;i++){const v=i*i%m;squares[v]=1;pairs.push([v,v*v%m,i%p===0]);}const q={squares,pairs};qcache.set(m,q);return q;}
 function local(m,p,a,b,c){a=(a%m+m)%m;b=(b%m+m)%m;c=(c%m+m)%m;const {squares,pairs}=table(m,p);for(const[v,w,nonunit]of pairs){if(squares[(a*w+b*v+c)%m]||nonunit&&squares[(c*w+b*v+a)%m])return true;}return false;}
 function image(A,B,ps,mods,positive){let out=[];for(const d0 of divisors(ps))for(const d of positive?[d0]:[d0,-d0]){let good=true;for(const[p,m]of mods){if(!local(m,p,d,A,B/d)){good=false;break;}}if(good)out.push(d);}return out;}
 function torsion(rs){let g=0;const ps=[];for(const p of pc){if((rs[1]-rs[0])%p===0||(rs[2]-rs[0])%p===0||(rs[2]-rs[1])%p===0)continue;const sq=table(p,p).squares;let n=1;for(let i=0;i<p;i++){const z=rs.reduce((v,r)=>v*((i-r)%p+p)%p,1);n+=!z?1:sq[z]?2:0;}ps.push([p,n]);g=gcd(g,n);if(g===4&&ps.every(([p])=>ps.some(([q,N])=>q!==p&&N%p!==0)))return {max:4,primes:ps};}return{max:g===4?0:g,primes:ps};}
 let rows=[],examined=0,rankZero=0;for(let c=Math.max(3,lowMax);c<=highMax;c++)for(let a=1;a<c;a++)for(let b=a+1;b<c;b++){if(gcd(gcd(a,b),c)>1)continue;examined++;const rs=[a*a,b*b,c*c],diff=[rs[1]-rs[0],rs[2]-rs[0],rs[2]-rs[1]],dis=[...new Set(diff.flatMap(sfds))],mods=[[2,64],[3,27],[5,25],[7,49],...dis.filter(p=>p>7&&p<=197).map(p=>[p,p]),[2,256],[3,81],...dis.filter(p=>p>7&&p<45).map(p=>[p,p*p])];let cert;
 for(let i=0;i<3&&!cert;i++){const d=rs[(i+1)%3]-rs[i],e=rs[(i+2)%3]-rs[i],A=-(d+e),B=d*e,t=e-d,p1=[...new Set([...sfds(Math.abs(d)),...sfds(Math.abs(e))])];const u=image(A,B,p1,mods,i===0);if(u.length>4)continue;const v=image(-2*A,t*t,sfds(Math.abs(t)),mods,false);if(u.length*v.length===4)cert={i,original:u,dual:v};}
 if(!cert)continue;rankZero++;const t=torsion(rs);if(![4,8,12].includes(t.max))throw Error('torsion bound');rows.push({radii:[a,b,c],...cert,orderWitness:t.primes});}
 return{limit,lowMax,highMax,examined,rankZero,rows};}
function branchList(radii){const [a,b,c]=radii.map(BigInt),s=a*a+b*b+c*c,g=(a*b*c)**2n,l=4n*((a*b)**2n+(a*c)**2n+(b*c)**2n)-s*s,seen=new Set,ans=[];for(const r of[a,b,c]){const h=s*r-2n*r**3n,key=String(h<0n?-h:h);if(!h||seen.has(key))continue;seen.add(key);const co=[4n*h,-l,-2n*s*h,h*h+4n*g],[L,M,N,C]=co;if(L*r**3n+M*r*r+N*r+C!==0n)throw Error('cubic root');const k=M+L*r,e=k*k-4n*L*(N+k*r),der=3n*L*r*r+2n*M*r+N;if(!e||!der)continue;if(e>=0n&&root(e)**2n===e)ans.push({type:'split',r:String(r),h:String(h),co:co.map(String)});else if(L*der>=0n&&root(L*der)**2n===L*der)ans.push({type:'neighbor',r:String(r),h:String(h),co:co.map(String)});}return ans;}
function extraTorsion(row){const e=row.radii.map(v=>BigInt(v)**2n),a=e[1]-e[0],b=e[2]-e[0],N=row.orderWitness.reduce((g,r)=>Number(gcd(BigInt(g),BigInt(r[1]))),0);
 if(![8,12].includes(N)||!row.orderWitness.every(([p])=>row.orderWitness.some(([q,M])=>p!==q&&M%p!==0)))throw Error('torsion order');
 const xs=new Map(e.map(x=>[String(x),R(x)])),sqtest=n=>n>=0n&&root(n)**2n===n;
 const good=x=>{const v=e.reduce((t,k)=>mul(t,sub(x,R(k))),R(1n));return sqtest(v[0])&&sqtest(v[1]);};function ins(x){if(!good(x))throw Error('rational torsion');xs.set(x.join('/'),x);}
 if(N===8)for(let i=0;i<3;i++){const w=(e[i]-e[(i+1)%3])*(e[i]-e[(i+2)%3]);if(!sqtest(w))continue;for(const s of[-1n,1n]){const x=R(e[i]+s*root(w));if(good(x))ins(x);}}
 if(N===12){let n=a*b,list=[1n];for(let p=2n;p*p<=n;p++){let k=0;while(n%p===0n){n/=p;k++;}if(k)list=list.flatMap(t=>Array.from({length:2*k+1},(_,j)=>t*p**BigInt(j)));}if(n>1n)list=list.flatMap(t=>[t,t*n,t*n*n]);
 for(const x of list){if(3n*x**4n-4n*(a+b)*x**3n+6n*a*b*x*x-(a*b)**2n!==0n)continue;const X=R(x+e[0]);if(!good(X))continue;ins(X);for(let i=0;i<3;i++)ins(add(R(e[i]),div(R((e[i]-e[(i+1)%3])*(e[i]-e[(i+2)%3])),sub(X,R(e[i])))));}}
 const all=[...new Map([...xs.values()].map(x=>[x.join('/'),x])).values()].sort(cmp);const nonbranch=all.filter(x=>!e.some(t=>cmp(x,R(t))===0));const rational=nonbranch.filter(x=>sqtest(x[0])&&sqtest(x[1])).map(x=>R(root(x[0]),root(x[1])).map(String));
 return{radii:row.radii,upper:N,order:4+2*nonbranch.length,all:all.map(x=>x.map(String)),rational};}
function givenContacts(x,provided){const found=new Map;let shapes=0,withPoint=0,nonzero=0,models=0,smooth=0;const masks=[64,63,65].map(m=>{const d=new Uint8Array(m);for(let k=0;k<m;k++)d[k*k%m]=1;return[m,d];});
 function ng(a,b){while(b)[a,b]=[b,a%b];return Math.abs(a);}
 function shape(xi){const m=xi.at(-1);if(xi.reduce(ng,0)!==1)return;const flip=xi.map((x,i)=>m-xi[5-i]);const first=xi.findIndex((x,i)=>x!==flip[i]);if(first>=0&&xi[first]>flip[first])return;shapes++;
 const pts=provided;
 if(!pts.length)return;withPoint++;nonzero+=pts.length;const tests=[...xi.map(v=>[v,1,0n]),...pts];
 for(const[n,d,w0]of pts){const D=BigInt(d),marks=xi.map(x=>D*BigInt(x)-BigInt(n));let W=[1n];for(const m of marks){const g=Array(W.length+1).fill(0n);for(let i=0;i<W.length;i++){g[i+1]+=W[i];g[i]-=m*W[i];}W=g;}if(W[0]!==w0*w0)throw Error('Taylor constant');
 for(const w of [w0,-w0]){const d1=R(W[1],2n*w),used=new Set;for(const[v,h,wy]of tests){const t=R(D*BigInt(v)-BigInt(n*h),BigInt(h));for(const sign of new Set([wy,-wy])){
 const y=R(D**3n*sign,BigInt(h)**3n);const s=t[0]?div(sub(sub(sub(y,R(w)),mul(d1,t)),mul(sq(t),t)),sq(t)):div(sub(R(W[2]),sq(d1)),R(2n*w));const key=s.join('/');if(used.has(key))continue;used.add(key);models++;
 const cf=[sub(mul(R(2n),s),R(W[5])),sub(add(sq(s),mul(R(2n),d1)),R(W[4])),sub(add(R(2n*w),mul(R(2n),mul(d1,s))),R(W[3])),sub(add(sq(d1),mul(R(2n*w),s)),R(W[2]))];if(!cf[0][0])continue;
 const den=lcm(d1[1],s[1]);const co=cf.map(x=>{const q=mul(x,R(den*den));if(q[1]!==1n)throw Error('denominator');return q[0];});const[L,M,N,C]=co,[a,b]=t;if(L*a**3n+M*a*a*b+N*a*b*b+C*b**3n)throw Error('root');const k=M*b+L*a,T=k*k-4n*L*(N*b*b+k*a),der=3n*L*a*a+2n*M*a*b+N*b*b;if(!T||!der)continue;smooth++;
 const verifySq=x=>x<0n?-1n:root(x)**2n===x?root(x):-1n;const sr=verifySq(T);let roots=null;if(sr>=0n)roots=[t,R(-k+sr,2n*L*b),R(-k-sr,2n*L*b)].map(z=>z.map(String));else if(verifySq(L*der)<0n)continue;
 // Equality of the coefficients in the original x-coordinate detects repeated root witnesses.
 const x0=BigInt(n),original=[L*D**3n,(M-3n*L*x0)*D*D,(3n*L*x0*x0-2n*M*x0+N)*D,-L*x0**3n+M*x0*x0-N*x0+C];
 const rem=original.reduce((a,b)=>gcd(a,b),0n),id=xi.join(',')+';'+original.map(v=>String(v/rem)).join(',');if(found.has(id))continue;
 const marked=marks.map(t=>{const y=mul(R(den),add(add(add(R(t*t),mul(s,R(t))),d1),R(w,t)));if(y[0]*y[0]!==y[1]*y[1]*(L*t**3n+M*t*t+N*t+C))throw Error('ordinate');return [String(t),y.map(String)];});
 found.set(id,{marks:xi,contact:[n,d,String(w)],offset:s.map(String),witness:t.map(String),co:co.map(String),roots,marked});
 }}}}}
 shape(x);return [...found.values()];}
function shortFromPoints(radii,points){
  const [a,b,c]=radii.map(BigInt),s=a*a+b*b+c*c;
  const g=(a*b*c)**2n,l=4n*((a*b)**2n+(a*c)**2n+(b*c)**2n)-s*s;
  const answers=[];
  for(const [p,d] of points){const v=R(BigInt(p),BigInt(d));
    for(const r of [v,neg(v)]){const v2=sq(r),w=radii.reduce((u,k)=>mul(u,sub(v2,R(BigInt(k)**2n))),R(1n));
      if(w[0]<0n||root(w[0])**2n!==w[0]||root(w[1])**2n!==w[1])throw Error('point');
      for(const sign of [-1n,1n]){const h=sub(mul(R(2n*sign),R(root(w[0]),root(w[1]))),mul(r,sub(mul(R(2n),v2),R(s))));if(!h[0])continue;
        const L=mul(R(4n),h),M=R(-l),N=mul(R(-2n*s),h),C=add(sq(h),R(4n*g));
        if(add(mul(add(mul(add(mul(L,r),M),r),N),r),C)[0])throw Error('factor');
        const k=add(M,mul(L,r)),disc=sub(sq(k),mul(R(4n),mul(L,add(N,mul(k,r))))),B=mul(L,add(N,mul(r,add(mul(R(2n),M),mul(R(3n),mul(L,r))))));
        if(!disc[0]||!B[0])continue;
        const issq=x=>x[0]>=0n&&root(x[0])**2n===x[0]&&root(x[1])**2n===x[1];
        if(issq(disc)||issq(B))answers.push([r.map(String),h.map(String),issq(disc)?'split':'neighbor']);
      }
    }
  }
  return answers;
}

function evaluateRow(row){
  const bound=row.orderWitness.reduce((v,y)=>Number(gcd(BigInt(v),BigInt(y[1]))),0);
  const group=bound===4?{order:4,rational:[]}:extraTorsion(row);
  const branch=branchList(row.radii).map(t=>[t.r,t.h,t.type]);
  const extra=shortFromPoints(row.radii,group.rational);
  const radii=row.radii, marks=[-radii[2],-radii[1],-radii[0],...radii];
  const pts=group.rational.flatMap(([a,b])=>[Number(a),-Number(a)].map(n=>{
    const d=Number(b),w2=marks.reduce((v,k)=>v*BigInt(n-k*d),1n);
    const w=root(w2);if(w*w!==w2)throw Error('sextic ordinate');return[n,d,w];
  }));
  const contact=givenContacts(marks,pts).map(z=>[z.contact,z.offset,z.roots?'split':'neighbor']);
  return [row.radii,row.i,row.original,row.dual,row.orderWitness,group.order,group.rational,branch,extra,contact];
}

const all=quotientDescent(80);
const records=all.rows.map(evaluateRow);
const files=[1,2,3,4].map(i=>'symmetric-contact-records-'+i+'.jsonl');
const expected=files.flatMap(file=>fs.readFileSync(path.join(__dirname,file),'utf8').trimEnd().split('\n').map(JSON.parse));
if(all.examined!==69256||records.length!==12201||JSON.stringify(expected)!==JSON.stringify(records))throw Error('rank and contact receipt');
const orders={},extra=[],eligible=[];
for(const [r,,,,,torsion,pts,branch,other,contact] of records){orders[torsion]=(orders[torsion]||0)+1;if(pts.length)extra.push([r,pts]);if(branch.length+other.length+contact.length)eligible.push(r);}
if(eligible.length!==304||extra.length!==3)throw Error('classification');
console.log(JSON.stringify({examined:all.examined,rankZero:records.length,orders,extra,eligible:eligible.length}));
