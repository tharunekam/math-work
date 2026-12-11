// Independent exact integer arithmetic replay; research only.
function experiment(){
const gcd=(a,b)=>b?gcd(b,a%b):a;
const norm=([a,b])=>a*a+b*b;
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const cj=([a,b])=>[a,-b];
const prod=zs=>zs.reduce(mul,[1n,0n]);
const pow=(z,k)=>prod(Array(k).fill(z));
const count=x=>x.toString(2).replace(/0/g,'').length;
function words(g,m){return g===0?[[]]:words(g-1,m).flatMap(w=>Array.from({length:m+1},(_,k)=>[...w,k]));}
function data(L,g){let used=1n,rows=[];for(let b=2;rows.length<L;b+=2){const P=[1n,BigInt(b)],V=[1n,BigInt(-3*b)],p=norm(P),q=norm(V);if(gcd(p,q)===1n&&gcd(p*q,used)===1n){rows.push([P,V]);used*=p*q;}}
 const ctx=[];const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;};
 for(let j=0;j<g;j++){const lo=10**(1+2*(j%4))+100*Math.floor(j/4);let p=lo+(1-lo%4+4)%4;const pair=[];while(pair.length<2){if(prime(p)&&gcd(BigInt(p),used)===1n){let z;for(let x=1;x*x<p;x++){const y=Math.floor(Math.sqrt(p-x*x));if(x*x+y*y===p){z=[BigInt(x),BigInt(y)];break;}}if(!z)throw Error('split');pair.push(z);used*=BigInt(p);}p+=4;}ctx.push(pair);}return [rows,ctx];}
function run(name,L,m,A,B,control=false){const g=A[0].length,[rows,ctx]=data(L,g);
 const cf=c=>prod(c.map((k,j)=>{const [u,v]=ctx[j];return prod([pow(u,k),pow(cj(u),m-k),pow(v,m-k),pow(cj(v),k)]);}));
 const Q=ctx.flat().reduce((p,z)=>p*norm(z),1n),R=rows.reduce((p,[u,v])=>p*(norm(u)>norm(v)?norm(u):norm(v)),Q**BigInt(m));
 const F=rows.map(([p,v],i)=>[cj(p),control&&i%2===0?v:cj(v)]);
 let sides=[[],[]], lookup=new Map();
 for(let w=0;w<2**L;w++){const z=prod(F.map((f,i)=>f[(w>>i)&1])),side=count(w)%2;for(const c of (side?B:A)){const t=mul(z,cf(c));sides[side].push({w,c,t});lookup.set(w+':'+c,t);}}
 const [aa,bb]=sides,n=aa.length; const check=(x,msg)=>{if(!x)throw Error(name+': '+msg);};
 check(bb.length===n,'balance');check(new Set([...aa.map(x=>x.t.join(',')),...bb.map(x=>x.t.map(t=>-t).join(','))]).size===2*n,'disjoint');
 check([...aa,...bb].every(x=>norm(x.t)<=R)&&[...aa,...bb].some(x=>norm(x.t)===R),'radius');
 check(R<Q**BigInt(m===1?2:4),'period');
 const palette=new Set(),selected=new Set(),fixed=new Set(),signatures=new Map();let gg=0n,minPin=n,checks=0;
 const dist=(a,b)=>norm([a[0]+b[0],a[1]+b[1]]);
 const valuation=(x,p)=>{let e=0;while(x%p===0n){x/=p;e++;}return e;};
 for(const a of aa){const pin=new Set();for(const b of bb){const D=dist(a.t,b.t);check(D>0n,'positive');palette.add(D);pin.add(D);gg=gcd(gg,D);
 const s=a.c.map((k,j)=>Math.abs(k-b.c[j]));if(!signatures.has(s.join(',')))signatures.set(s.join(','),[a.c,b.c]);
 if(s.every(k=>k===0)&&count(a.w^b.w)===1)selected.add(D);if(a.w===0&&b.w===1)fixed.add(D);
 for(let j=0;j<g;j++){const d=s[j];for(const z of ctx[j]){const v=valuation(D,norm(z));check(d?v===m-d:v>=m,'valuation');checks++;}}}
 minPin=Math.min(minPin,pin.size);}
 const witnesses=new Set();for(const [a,b] of signatures.values())for(let w=0;w<2**L;w+=2)if(count(w)%2===0){const d=dist(lookup.get(w+':'+a),lookup.get((w|1)+':'+b));check(!witnesses.has(d),'witness');witnesses.add(d);}
 return {name,n,K:palette.size,selected:selected.size,signatureCount:signatures.size,witnesses:witnesses.size,fixedPairPalette:fixed.size,minPin,valuationChecks:checks,gcd:gg.toString(),contextGcd:gcd(gg,Q).toString(),Q:Q.toString(),radiusSquared:R.toString()};}
const configs=[];let M=words(6,1);configs.push(['binary-shared',3,1,M,M],['binary-shared-control',3,1,M,M,true]);M=words(7,1);configs.push(['binary-parity-disjoint',3,1,M.filter(c=>c.reduce((x,y)=>x+y)%2===0),M.filter(c=>c.reduce((x,y)=>x+y)%2===1)],['binary-halfspace-disjoint',3,1,M.filter(c=>c[0]===0),M.filter(c=>c[0]===1)]);M=words(8,1).filter(c=>c.reduce((x,y)=>x+y)===4);configs.push(['binary-correlated-weight',2,1,M,M]);M=words(4,2).filter(c=>c.reduce((x,y)=>x+y)===4);configs.push(['ternary-shifted-weight',3,3,M,M.map(c=>c.map(x=>x+1))]);for(let h=1;h<=4;h++){M=words(h,1);configs.push(['cross-erased-'+h,h===1?2:3,2,M.map(c=>[...c.map(x=>2*x),...Array(h).fill(1)]),M.map(c=>[...Array(h).fill(1),...c.map(x=>2*x)])]);}
const results=configs.map(c=>run(...c));return {completeEdges:results.reduce((s,r)=>s+r.n*r.n,0),valuationChecks:results.reduce((s,r)=>s+r.valuationChecks,0),results};
}
console.log(JSON.stringify(experiment(),null,2));
