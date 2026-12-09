function momentsTest(){
 const norm=([x,y])=>x*x+y*y,orb=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]],gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const pool=[];for(let x=1;x<=6;x++)for(let y=0;y<=6;y++)pool.push([BigInt(x),BigInt(y)]);
 let tested=0,integerPins=0,exceptional=0,duplicateMissing=0;const samples=[];
 for(let i=0;i<pool.length;i++)for(let j=0;j<i;j++){
 const b=pool[i],c=pool[j],B=norm(b),C=norm(c);if(B===C)continue;
 const lines=orb(b).flatMap(u=>orb(c).map(v=>[u[0]-v[0],u[1]-v[1]])),seen=new Set();
 for(let k=0;k<16;k++)for(let l=0;l<k;l++){
 const [x,y]=lines[k],[u,v]=lines[l],det=x*v-y*u;if(!det)continue;
 let D=2n*det,X=(B-C)*(v-y),Y=(B-C)*(x-u);const g=gcd(gcd(X,Y),D);X/=g;Y/=g;D/=g;if(D<0n){X=-X;Y=-Y;D=-D}
 const id=[X,Y,D].join();if(seen.has(id))continue;seen.add(id);
 const A=X*X+Y*Y,bN=B*D*D,cN=C*D*D;
 const labels=z=>orb(z).map(([u,v])=>A+D*D*(u*u+v*v)-2n*D*(X*u+Y*v));
 const L=labels(b),M=labels(c),shared=[...new Set(L)].filter(z=>M.includes(z));if(shared.length!==3)continue;
 const sum=arr=>arr.reduce((a,b)=>a+b,0n);
 const f=sum(L)-sum(shared),h=sum(M)-sum(shared);
 if(2n*f!==4n*A+5n*bN-3n*cN||2n*h!==4n*A-3n*bN+5n*cN)throw Error("missing formula");
 if((f-A-bN)**2n>4n*A*bN||(h-A-cN)**2n>4n*A*cN)throw Error("moment filter");
 tested++;if(D===1n)integerPins++;if(B===2n*C||C===2n*B)exceptional++;if(shared.includes(f)||shared.includes(h))duplicateMissing++;
 if(samples.length<4||D===1n&&samples.length<8)samples.push({b:b.map(String),c:c.map(String),pin:[X,Y,D].map(String),scaledShared:shared.map(String),scaledMissing:[f,h].map(String)});
 }
 }
 return {tested,integerPins,exceptional,duplicateMissing,samples};
}
console.log(JSON.stringify(momentsTest(),null,2));
