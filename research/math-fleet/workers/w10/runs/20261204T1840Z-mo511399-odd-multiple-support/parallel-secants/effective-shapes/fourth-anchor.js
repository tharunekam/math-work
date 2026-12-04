function fourVieta(K,maybeSkip=true){
 const cap=36*(K+1)*K**4;if(!Number.isSafeInteger(cap)||cap>2**51)throw Error("increase arithmetic range only with exact roster");
 const old=new Set(["1,3,4"]),gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return a;};
 for(let k=0;k<=150;k++){let n=k===0?50:12,U=[0n,1n];for(let j=0;j<2*n;j++)U.push(BigInt(k+2)*U.at(-1)-U.at(-2)+2n);
 for(let j=2;j<=n;j++)for(let i=1;i<j;i++)if(gcd(i,j)===1&&U[j]<=5000n&&U[i+j]<=100000000n)old.add([U[i],U[j],U[i+j]].join(","));}
 const mods=[64*63*65,11*17*19*23,29*31*37,41*43*47], tables=mods.map(m=>{const v=new Uint8Array(m);for(let i=0;i<m;i++)v[i*i%m]=1;return v;});
 const stats={K,cap,visited:0,previous:0,newCurves:0,exactTests:0,histogram:{}},hit=[];
 function root(n){let v=1n<<BigInt((n.toString(2).length+1)>>1);while(true){const t=(v+n/v)>>1n;if(t>=v)return v*v===n?v:null;v=t;}}
 function visit(k,a,b,c){stats.visited++;if(maybeSkip&&old.has(a+","+b+","+c)){stats.previous++;return;}stats.newCurves++;
 const res=mods.map(m=>[a%m,b%m,c%m]),xs=[];let A,B,C;
 for(let x=1;x<=K;x++){
  let yes=true;for(let j=0;j<mods.length;j++){const m=mods[j],t=res[j],h=(1+t[0]*x)%m*((1+t[1]*x)%m)%m*((1+t[2]*x)%m)%m;if(!tables[j][h]){yes=false;break;}}
  if(!yes)continue;stats.exactTests++;if(!A){A=BigInt(a);B=BigInt(b);C=BigInt(c);}const X=BigInt(x),z=(1n+A*X)*(1n+B*X)*(1n+C*X);const y=root(z);if(y!==null)xs.push([x,y.toString()]);
 }
 stats.histogram[xs.length]=(stats.histogram[xs.length]||0)+1;if(xs.length>=4)hit.push({k,abc:[a,b,c],xs});
 }
 function jump(k,a,b,c){visit(k,a,b,c);let z=2*(a+c)+k*a*c-b;if(z<=cap/a/c)jump(k,a,c,z);z=2*(b+c)+k*b*c-a;if(z<=cap/b/c)jump(k,b,c,z);}
 visit(-1,1,3,4);for(let k=0;;k++){const b=k+4,c=(k+3)**2;if(b*c>cap)break;jump(k,1,b,c);}
 return {stats,hit};
}
if(require.main===module)console.log(JSON.stringify(fourVieta(500),null,2));
