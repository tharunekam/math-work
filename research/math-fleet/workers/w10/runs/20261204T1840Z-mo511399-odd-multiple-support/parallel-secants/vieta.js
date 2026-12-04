function parallelVieta(T,oldMax=0,controls=false){
 if(T<6||T>60000)throw Error("bounded roster arithmetic");
 const Cmax=Math.floor(T*T*T/9), old=new Set(["1,3,4"]);
 const st={T,Cmax,visited:0,previousExcluded:0,scanned:0,sums:0,squareSlopes:0,wide:0,intercepts:0,rooted:0,doubleGroups:0};
 const hits=[],single=[],byk0={};const gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c;}return a;};
 function gcdInv(a,b){let x=1n,y=0n;while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}if(a!==1n)throw Error("noncoprime");return x;}
 function supRoot(z){if(z<0n)return null;let y=BigInt(Math.round(Math.sqrt(Number(z))));if(y*y!==z)return null;return y;}
 for(let k=0;k<=150;k++){const h=k===0?50:12,u=[0n,1n];for(let j=0;j<2*h;j++)u.push(BigInt(k+2)*u.at(-1)-u.at(-2)+2n);
  for(let n=2;n<=h;n++)for(let m=1;m<n;m++){if(gcd(m,n)>1||u[n]>5000n||u[m+n]>100000000n)continue;old.add([u[m],u[n],u[m+n]].join(","));}}
 function split(S,V,W){
  if(V<=0||W<=0||V>=S*S/3||W>(S/3)**3+2)return null;
  const f=x=>((x-S)*x+V)*x-W;
  let low=0,hi=Math.floor(S/3);
  while(low<hi){let m=Math.floor((low+hi+1)/2);if(3*m*m-2*S*m+V>=0)low=m;else hi=m-1;}
  if(f(low)<0)return null;hi=low;low=1;while(low<hi){let m=Math.floor((low+hi)/2);if(f(m)>=0)hi=m;else low=m+1;}
  const x=low;if(f(x)!==0||W%x)return null;const R=S-x,dd=R*R-4*W/x;if(dd<=0)return null;const d=Math.round(Math.sqrt(dd));if(d*d!==dd||(R-d)%2)return null;const y=(R-d)/2,z=(R+d)/2;
  return x<y&&y<z&&x*y+x*z+y*z===V?[x,y,z]:null;
 }
 function visit(k,a,b,c){
  const C=a*b*c;if(C>Cmax)return;
  st.visited++;const key=[a,b,c].join(",");
  if(old.has(key)){st.previousExcluded++;return;}
  st.scanned++;const A=a+b+c,B=a*b+a*c+b*c,AA=BigInt(A),CC=BigInt(C),gg=gcd(C,2);
  let S0=Math.max(6,oldMax+1,Math.floor(Math.cbrt(9*C))-1);const table=wheel(B,C);
  for(let idx=0;idx<table.length;idx++){const off=table[idx];for(let S=S0+((off-S0)%1155+1155)%1155;S<=T;S+=1155){
   st.sums++;const m=Math.round(Math.sqrt(B+C*S));const approx=B+C*S;if(Math.abs(m*m-approx)>4*Number.EPSILON*approx)continue;
   const M=BigInt(m),mb=M*M,exact=BigInt(B)+CC*BigInt(S);if(mb!==exact)continue;
   st.squareSlopes++;const mod=CC/BigInt(gg),nmin=-(4n*M**3n/(27n*CC)),nmax=-M-1n;
   if(nmax-nmin<mod)continue;st.wide++;if(A%gg)continue;
   const inv=gcdInv(2n*M/BigInt(gg),mod),res=(AA/BigInt(gg)*inv%mod+mod)%mod;
   let n=nmin+((res-nmin)%mod+mod)%mod;const tri=[];
   for(;n<=nmax;n+=mod){if((n*n-1n)%CC)continue;st.intercepts++;
    const vb=(AA-2n*M*n)/CC,wb=(n*n-1n)/CC;if(vb>BigInt(S*S)||wb>BigInt(S)**3n)continue;
    const x=split(S,Number(vb),Number(wb));if(!x)continue;st.rooted++;const p={abc:[a,b,c],k,m,S,n:String(n),x,y:[]};
    for(const X of x){const t=BigInt(X),sq=(1n+BigInt(a)*t)*(1n+BigInt(b)*t)*(1n+BigInt(c)*t),y=M*t+n;if(y*y!==sq)throw Error("substitution");p.y.push(String(y));}
    for(const q of tri){if(new Set([...x,...q.x]).size===6){hits.push([q,p]);st.doubleGroups++;}}
    tri.push(p);if(single.length<200)single.push(p);
   }
  }}
 }
 const square=(mod)=>{let q=new Uint8Array(mod);for(let i=0;i<mod;i++)q[i*i%mod]=1;return q;},q3=square(3),q5=square(5),q7=square(7),q11=square(11),WC=new Map;
 function wheel(B,C){const c=C%1155,b=B%1155, key=1155*c+b;if(WC.has(key))return WC.get(key);const ans=[];for(let s=0;s<1155;s++){let u=b+c*s;if(q3[u%3]&&q5[u%5]&&q7[u%7]&&q11[u%11])ans.push(s);}WC.set(key,ans);return ans;}
 function jump(k,a,b,c){visit(k,a,b,c);let d=2*(a+c)+k*a*c-b;if(d<=Cmax/a/c)jump(k,a,c,d);d=2*(b+c)+k*b*c-a;if(d<=Cmax/b/c)jump(k,b,c,d);}
 if(controls)return split;
 if(Cmax>=12)visit(-1,1,3,4);
 for(let k=0;;k++){const b=k+4,c=(k+3)**2;if(b*c>Cmax)break;jump(k,1,b,c);}
 return {stats:st,hits,single,oldCount:old.size,scope:"All primitive, pairwise distinct, with a common triad sum in the specified range after old certified roster exclusions"};
}
if (require.main===module) {
 console.log(JSON.stringify([parallelVieta(5000,200),parallelVieta(60000,5000)],null,2));
}
