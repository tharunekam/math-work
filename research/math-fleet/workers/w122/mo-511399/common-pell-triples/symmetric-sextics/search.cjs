function analyzePencils(K,N,D) {
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0?-a:a;}
 function bg(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
 function frac(a,b){if(b<0n){a=-a;b=-b;}const g=bg(a,b);return [a/g,b/g];}
 function sqrt(x){if(x<0n)return -1n;if(!x)return 0n;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){const y1=(y+x/y)>>1n;if(y1>=y)return y*y===x?y:-1n;y=y1;}}
 const lim=Math.max(N*N,K*K*D*D),sf=new Int32Array(lim+1);for(let j=1;j<=lim;j++)sf[j]=j;for(let j=2;j*j<=lim;j++)for(let m=j*j;m<=lim;m+=j*j)while(sf[m]%(j*j)===0)sf[m]/=j*j;
 const seen=new Set,split=[],neigh=[];let layers=0,points=0,checked=0,degenerate=0;
 function consider(a,b,c,n,d,y){if(gcd(gcd(a,b),c)>1)return;const x=BigInt(n),v=BigInt(d),S=[a,b,c].map(BigInt).map(u=>u*u),s=S[0]+S[1]+S[2],g=S[0]*S[1]*S[2],l=4n*(S[0]*S[1]+S[0]*S[2]+S[1]*S[2])-s*s;if(!l)return;
 points++;const p=2n*x*x*x-s*x*v*v;for(const h of new Set([y,-y])){const k=p-2n*h;if(!k)continue;const [t,h0]=frac(4n*k*x+l*v**4n,4n*k*v);if(!t)continue;
 const key=[a,b,c,String(t<0n?-t:t),String(h0)].join(',');if(seen.has(key))continue;seen.add(key);
 const [L,M,R,C]=[16n*l*t*h0,-16n*l*t*t+(-8n*l*s+64n*g)*h0*h0,(8n*l*s-128n*g)*t*h0,64n*g*t*t+l*l*h0*h0];
 if(L*x**3n+M*x*x*v+R*x*v*v+C*v**3n!==0n)throw Error('root verification');
 const tmp=M*v+L*x,nc=R*v*v+tmp*x,disc=tmp*tmp-4n*L*nc,der=3n*L*x*x+2n*M*x*v+R*v*v;if(!der||!disc){degenerate++;continue;}checked++;
 const tag=[a,b,c,String(t),String(h0),n,d],dsc=sqrt(disc);if(dsc>=0n){split.push({model:tag,roots:[frac(x,v),frac(-tmp+dsc,2n*L*v),frac(-tmp-dsc,2n*L*v)].map(q=>q.map(String))});}else if(sqrt(L*der)>=0n){neigh.push(tag);}
 }}
 for(let a=1;a<K;a++)for(let b=a+1;b<K;b++)for(let c=b+1;c<=K;c++)if(gcd(gcd(a,b),c)===1){layers++;for(const n of[a,b,c])consider(a,b,c,n,1,0n);}
 for(let d=1;d<=D;d++)for(let n=0;n<=N;n++){if(gcd(n,d)!==1)continue;const v=[],ids=new Map;
 for(let a=1;a<=K;a++){const f=n*n-d*d*a*a,u=(f<0?-1:1)*sf[Math.abs(f)];v[a]=u;if(!u)continue;if(!ids.has(u))ids.set(u,[]);ids.get(u).push(a);}
 for(let a=1;a<K;a++){if(!v[a])continue;for(let b=a+1;b<K;b++){if(!v[b])continue;const g=gcd(v[a],v[b]),j=v[a]/g*(v[b]/g);for(const c of(ids.get(j)||[]))if(c>b){const W=[a,b,c].reduce((r,s)=>r*BigInt(n*n-d*d*s*s),1n),y=sqrt(W);if(y<0n)throw Error('kernel');consider(a,b,c,n,d,y);}}}}
 return{K,N,D,layers,points,checked,degenerate,split,neigh};}
const [K=48,N=1200,D=18]=process.argv.slice(2).map(Number);
console.log(JSON.stringify(analyzePencils(K,N,D),null,2));
