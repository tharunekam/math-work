'use strict';
function census(){
const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a};
const K=(a,b=0n,d=1n)=>{a=BigInt(a);b=BigInt(b);d=BigInt(d);if(!d)throw Error("zero denominator");const g=gcd(gcd(a,b),d)*(d<0n?-1n:1n);return [a/g,b/g,d/g]};
const zero=K(0),one=K(1),key=a=>a.join(","),eq=(a,b)=>key(a)===key(b),is0=a=>a[0]===0n&&a[1]===0n;
const add=(a,b)=>K(a[0]*b[2]+b[0]*a[2],a[1]*b[2]+b[1]*a[2],a[2]*b[2]);
const neg=a=>[-a[0],-a[1],a[2]],sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>K(a[0]*b[0]+5n*a[1]*b[1],a[0]*b[1]+a[1]*b[0],a[2]*b[2]);
const scale=(a,k)=>K(a[0]*BigInt(k),a[1]*BigInt(k),a[2]);
const div=(a,b)=>mul(a,K(b[0]*b[2],-b[1]*b[2],b[0]*b[0]-5n*b[1]*b[1]));
const sq=a=>mul(a,a);
const sign=(a,emb=1)=>{const x=a[0],y=a[1]*BigInt(emb);if(x===0n)return y>0n?1:y<0n?-1:0;if(y===0n||((x>0n)===(y>0n)))return x>0n?1:-1;return x*x>5n*y*y?(x>0n?1:-1):(y>0n?1:-1)};
const isqrt=n=>{if(n<0n)return null;if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x*x===n?x:null;x=y}};
const rationalSqrt=a=>{if(a[1]!==0n||a[0]<0n)return null;let p=isqrt(a[0]),q=isqrt(a[2]);return p===null||q===null?null:K(p,0,q)};
const sqrtK=s=>{if(is0(s))return zero;if(s[1]===0n){const a=rationalSqrt(s);if(a)return a;const b=rationalSqrt(div(s,K(5)));if(b)return K(0,b[0],b[2]);return null}
const n=isqrt(s[0]*s[0]-5n*s[1]*s[1]);if(n===null)return null;for(const u of [n,-n]){let x=rationalSqrt(K(s[0]+u,0,2n*s[2]));if(x&&!is0(x)){let y=div(K(s[1],0,2n*s[2]),x),h=add(x,K(0,y[0],y[2]));if(eq(sq(h),s))return h}}return null};
const digs=x=>Array.from({length:4},(_,i)=>Math.floor(x/3**i)%3),enc=a=>a.reduce((s,x,i)=>s+((x%3+3)%3)*3**i,0);
const fm=(a,b)=>{let c=Array(7).fill(0);digs(a).forEach((x,i)=>digs(b).forEach((y,j)=>c[i+j]+=x*y));for(let k=6;k>=4;k--){c[k-4]+=c[k];c[k-3]+=2*c[k]}return enc(c.slice(0,4))};
const norm=a=>{let r=1;for(let i=0;i<10;i++)r=fm(r,a);return r};
const diff=(a,b)=>enc(digs(a).map((x,i)=>x-digs(b)[i]));
const cases=[["A",[0,1,3,5,10,23,27,29,34,43,57],[[1,0],[-1,3],[1,2],[-1,5],[0,1],[1,1],[-1,4]]],["B",[0,1,3,11,14,35,39,43,56,65,71],[[1,0],[8,-3],[4,-1],[11,-4],[15,-5],[1,1],[29,-11]]]];
const results=[];
for(const [name,pts,vs] of cases){
 const P=vs.map(([a,b])=>K(2*a+3*b,b)),pal=new Map([1,2,43,44,75,76,77].map((l,i)=>[l,P[i]])),old=new Set(P.map(key)),n=11;
 const d=pts.map(a=>pts.map(b=>a===b?zero:pal.get(norm(diff(a,b)))));
 const gram=(i,j)=>sub(add(d[0][i],d[0][j]),d[i][j]),G=gram(1,1),H=gram(1,2),J=gram(2,2),D=sub(mul(G,J),sq(H)),den=scale(D,2);
 const V=pts.map((_,i)=>[gram(1,i),gram(2,i)]);
 const vsu=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])],vad=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],vsc=(a,k)=>a.map(x=>mul(x,k));
 const bil=(a,b)=>add(sub(mul(J,mul(a[0],b[0])),mul(H,add(mul(a[0],b[1]),mul(a[1],b[0])))),mul(G,mul(a[1],b[1])));
 const Q=a=>bil(a,a),dist=(a,b)=>div(Q(vsu(a,b)),den),F=V.map(Q);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(!eq(dist(V[i],V[j]),d[i][j]))throw Error("metric mismatch");
 const seen=new Map(),nonfield=[],stat={circumcenters:0,circleLines:0,realCircleLines:0,nonfieldLines:0,nonfieldSurvivors:0};
 function record(p){const vals=V.map(v=>key(dist(p,v)));if(vals.includes(key(zero)))return;let fresh=[...new Set(vals.filter(x=>!old.has(x)))].sort();if(fresh.length>5)return;seen.set(p.map(key).join(";"),{p:p.map(key),fresh})}
 function circleLine(c,r,v,R){stat.circleLines++;const q=Q(v);if(is0(q))throw Error("zero direction");
 const w=vad(c,vsc(v,div(sub(R,scale(bil(v,c),2)),scale(q,2))));
 const row=[sub(mul(J,v[0]),mul(H,v[1])),sub(mul(G,v[1]),mul(H,v[0]))],u=[neg(row[1]),row[0]];
 const S=div(sub(mul(den,r),Q(vsu(w,c))),Q(u));
 if(sign(S,1)<0&&sign(S,-1)<0)return;stat.realCircleLines++;
 const root=sqrtK(S);if(root!==null){record(vad(w,vsc(u,root)));if(!is0(root))record(vad(w,vsc(u,neg(root))));return}
 stat.nonfieldLines++;
 const vals=V.map(v=>{const z=vsu(w,v),A=div(add(Q(z),mul(S,Q(u))),den),B=div(scale(bil(z,u),2),den);return [A,B]});
 if(vals.some(([a,b])=>is0(a)&&is0(b)))return;
 const fresh=new Set(vals.filter(([a,b])=>!is0(b)||!old.has(key(a))).map(([a,b])=>key(a)+";"+key(b)));
 if(fresh.size<=5){stat.nonfieldSurvivors++;nonfield.push({w:w.map(key),u:u.map(key),S:key(S),fresh:fresh.size,embeddings:[1,-1].filter(e=>sign(S,e)>0),spokes:vals.map(x=>x.map(key))})}
 }
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
 const v=vsu(V[j],V[i]),base=sub(F[j],F[i]);
 // All points with two old spokes.
 for(const r of P)for(const s of P)circleLine(V[i],r,v,sub(base,mul(den,sub(s,r))));
 // One old spoke plus an equal-distance pair (whether fresh or old).
 for(let h=0;h<n;h++)for(const r of P)circleLine(V[h],r,v,base);
 // Any triple of equal-distance spokes.
 const row=v=>[scale(sub(mul(J,v[0]),mul(H,v[1])),2),scale(sub(mul(G,v[1]),mul(H,v[0])),2)];
 const [a,b]=row(v);for(let k=j+1;k<n;k++){const [c,e]=row(vsu(V[k],V[i])),E=sub(mul(a,e),mul(b,c));if(is0(E))continue;stat.circumcenters++;const S=sub(F[k],F[i]);record([div(sub(mul(base,e),mul(b,S)),E),div(sub(mul(a,S),mul(c,base)),E)])}
 }
 const candidates=[...seen.values()].sort((a,b)=>a.p.join(";").localeCompare(b.p.join(";")));
 const hist={};for(const c of candidates)hist[c.fresh.length]=(hist[c.fresh.length]||0)+1;
 results.push({name,stat,hist,candidates,nonfield});
}
return results;
}
console.log(JSON.stringify(census()));
