// Exact all-index regular Vega proof. Run node verify-regular-all.mjs.

function region(c,p,order,mask,pivot){
 const caps=[[1,0],[1,-p-c],[1,-1],[1,-p],[1,-c],[1,-1-p],[0,1+p],[0,1-p]];
 if(mask>>pivot&1||caps[pivot].every(x=>x===0)||caps.some((v,j)=>(mask>>j&1)&&v.every(x=>x===0)))return null;
 const sum=a=>a.reduce((s,t)=>s+t,0),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
 // Coordinates are [X,Y,Z,T,D]; the represented point is (X,Y,Z,T)/D.
 const full=caps.map((z,j)=>mask>>j&1?z:[0,0]),R0=9-2*sum(full.map(z=>z[0])),R1=-(1+3*(c+p))-2*sum(full.map(z=>z[1]));
 const cons=[];function ord(i,j){let a=[0,0,0,0,0];a[i]++;if(j!==null)a[j]--;cons.push(a)}
 ord(order[0],null);ord(order[1],order[0]);ord(order[2],order[1]);
 for(let j=0;j<3;j++){let a=[0,0,0,-[0,c,1][j],1];a[j]=-1;cons.push(a)}
 cons.push([-2,-2,-2,-(c+1),3],[-2,-2,-2,R1,R0],[2,2,2,2*caps[pivot][1]-R1,2*caps[pivot][0]-R0]);
 // All spatial entries have magnitude <= 2 and all other entries <= 40.
 // Cross-products are <= 8, determinants <= 48, Cramer numerators <= 960,
 // clipped row coefficients <= 7680, and every endpoint product <= 7680^2.
 if(!cons.every(h=>h.every((v,j)=>Number.isInteger(v)&&Math.abs(v)<=(j<3?2:40))))throw Error('unsafe input coefficient');
 const pts=new Map();const add=(a,b,t,e,d)=>{const q=a.map((v,j)=>v*e+b[j]*t).concat([d*t,d*e]),g=q.reduce(gcd);if(!q.every(Number.isSafeInteger)||g<=0)throw Error('vertex arithmetic');const u=q.map(v=>v/g);pts.set(u.join(','),u);};
 for(let i=0;i<9;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  const A=cons[i],B=cons[j],C=cons[k],u=cross(B,C),v=cross(C,A),w=cross(A,B),det=dot(A,u);if(!det)continue;
  const d=Math.abs(det),sign=Math.sign(det),constant=u.map((s,r)=>-sign*(s*A[4]+v[r]*B[4]+w[r]*C[4])),slope=u.map((s,r)=>-sign*(s*A[3]+v[r]*B[3]+w[r]*C[3]));
  let ln=0,ld=1,hn=1,hd=13,legal=true;
  for(const h of cons){const b=dot(h,constant)+d*h[4],s=dot(h,slope)+d*h[3];
   if(s>0&&(-b)*ld>ln*s){ln=-b;ld=s;}else if(s<0&&b*hd<hn*(-s)){hn=b;hd=-s;}else if(!s&&b<0){legal=false;break;}
  }if(!legal||ln*hd>hn*ld)continue;add(constant,slope,ln,ld,d);add(constant,slope,hn,hd,d);
 }
 const P=[...pts.values()];if(!P.some(q=>q[3]>0))return null;
 cons.push([0,0,0,1,0],[0,0,0,-13,1]);const sl=(h,z)=>sum(h.map((v,i)=>v*z[i]));
 if(!P.every(z=>z[4]>0&&cons.every(h=>sl(h,z)>=0)))throw Error('infeasible enumerated vertex');
 const facets=cons.map(h=>P.flatMap((z,i)=>sl(h,z)===0?[i]:[]));
 return {P,facets,c,p,order,mask,pivot,caps};
}

function certify(poly,limit=18){
 const {facets,c,p,order,mask,pivot}=poly, P=poly.P.map(z=>z.map(BigInt)), C=BigInt(c), b=BigInt(p), caps=poly.caps.map(z=>z.map(BigInt)),ell=[2n-C,-C,C],cache=new Map();
 let leaves=0,halves=0,depth=0,controls=0,maxden=0n,fail=0;
 const gcd=(x,y)=>y?gcd(y,x%y):(x<0n?-x:x);
 function values(z){const key=z.join(',');let r=cache.get(key);if(r)return r;
  const T=z[3],D=z[4],H=caps.map(([a,s],j)=>mask>>j&1?2n*(a*D+s*T):0n);
  H[pivot]=9n*D-(1n+3n*(b+C))*T-2n*(z[0]+z[1]+z[2])-H.reduce((a,k)=>a+k,0n);
  let bare=H[6]*H[7]-4n*(D-(b+C)*T)*(D-T)-2n*(D-C*T)*(D+(1n-b+C)*T);
  for(let j=0;j<6;j++)bare+=H[j]*(H[(j+1)%6]+2n*z[j%3]+H[6+j%2]);
  const h=ell.map((e,j)=>z[j]+z[(j+1)%3]-D-e*T);
  r=[bare+4n*z[order[0]]*z[order[1]],bare,...h.map(x=>2n*x*(x+3n*T)),...h.map(x=>x+3n*T)];cache.set(key,r);return r;
 }
 function pass(V){
  const a=V.map(values), I=[0,1,2].filter(i=>a.every(v=>v[5+i]>=0n));
  let ln=0n,ld=1n,hn=1n,hd=1n,n=0;
  for(let i=0;i<V.length;i++)for(let j=0;j<=i;j++){let q;if(i===j)q=a[i].slice(0,5).map(x=>2n*x);else{
    const s=V[i].map((x,k)=>x+V[j][k]),v=values(s);q=v.slice(0,5).map((x,k)=>x-a[i][k]-a[j][k]);}
   const A=q[0],B=I.reduce((s,k)=>s+q[2+k],q[1]);n++;
   if(A<0n){if(B<0n)return false;const u=-A,v=B-A;if(u*ld>ln*v){ln=u;ld=v;}}
   if(B<0n){if(A<0n)return false;const u=A,v=A-B;if(u*hd<hn*v){hn=u;hd=v;}}
   if(ln*hd>hn*ld)return false;
  } controls+=n;return true;
 }
 function dim(U){const M=U.map(i=>P[i].slice());let d=0;for(let k=0;k<5&&d<M.length;k++){let t=d;while(t<M.length&&M[t][k]===0n)t++;if(t===M.length)continue;
   [M[d],M[t]]=[M[t],M[d]];for(let j=d+1;j<M.length;j++){if(!M[j][k])continue;const a=M[d][k],b=M[j][k];M[j]=M[j].map((v,h)=>a*v-b*M[d][h]);const g=M[j].reduce(gcd,0n);if(g)M[j]=M[j].map(v=>v/g);}
   d++;}return d-1;
 }
 function split(V,d){depth=Math.max(depth,d);if(pass(V)){leaves++;return;}if(d>=limit){fail++;return;}
  let ii=1,jj=0,best=-1;for(let i=1;i<V.length;i++)for(let j=0;j<i;j++){let ds=0;for(let k=0;k<4;k++){const dx=Number(V[i][k])/Number(V[i][4])-Number(V[j][k])/Number(V[j][4]);ds+=dx*dx}if(ds>best){best=ds;ii=i;jj=j;}}
  const x=V[ii],y=V[jj],m=x.slice(0,4).map((v,k)=>v*y[4]+y[k]*x[4]).concat([2n*x[4]*y[4]]),g=m.reduce(gcd,0n),Z=m.map(v=>v/g),L=V.slice(),R=V.slice();if(Z[4]>maxden)maxden=Z[4];L[ii]=Z;R[jj]=Z;halves++;split(L,d+1);split(R,d+1);
 }
 function simplices(U,d){if(U.length===d+1)return[U];const first=U[0],seen=new Set(),ans=[];
  for(const F of facets){if(F.includes(first))continue;const u=U.filter(i=>F.includes(i)),k=u.join(',');if(seen.has(k)||u.length<d||dim(u)!==d-1)continue;seen.add(k);
   for(const v of simplices(u,d-1))ans.push([first,...v]);}
  if(!ans.length)throw Error('incomplete pulling triangulation');return ans;
 }
 if(pass(P))leaves++;else{const U=P.map((_,i)=>i);for(const S of simplices(U,dim(U)))split(S.map(i=>P[i]),0);}
 return {leaves,halves,depth,controls,fail,maxden:String(maxden)};
}

function casecheck(c,p,order,region,certify){const z={c,p,order,polytopes:0,leaves:0,halves:0,depth:0,controls:0,failed:0,maxden:0,failures:[]};for(let mask=0;mask<256;mask++)for(let pivot=0;pivot<8;pivot++){const q=region(c,p,order,mask,pivot);if(!q)continue;const s=certify(q);z.polytopes++;z.leaves+=s.leaves;z.halves+=s.halves;z.controls+=s.controls;z.depth=Math.max(z.depth,s.depth);z.maxden=Math.max(z.maxden,Number(s.maxden));z.failed+=s.fail;if(s.fail)z.failures.push([mask,pivot,s.fail]);}return z;}

const orders=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const cases=[];
for(let c=0;c<=1;c++)for(let p=0;p<=1;p++)for(const order of orders)cases.push(casecheck(c,p,order,region,certify));
const totals=Object.fromEntries(['polytopes','leaves','halves','controls','failed'].map(k=>[k,cases.reduce((a,s)=>a+s[k],0)]));
const out={schema:1,interval:'0 < t <= 1/13',method:'exact rational convex-cell quadratic lower bounds',totals,max_depth:Math.max(...cases.map(s=>s.depth)),cases};
if(totals.failed||cases.length!==24)throw Error('unproved case: '+JSON.stringify(out));
process.stdout.write(JSON.stringify(out,null,2)+'\n');
